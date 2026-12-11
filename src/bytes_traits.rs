use crate::storage::BytesStorage;
use bytes::{buf::UninitSlice, BufMut};
use heapless::LenType;

unsafe impl<S: BytesStorage + ?Sized, LenT: LenType> BufMut for crate::BytesInner<LenT, S> {
    fn remaining_mut(&self) -> usize {
        self.bytes.remaining_mut()
    }
    unsafe fn advance_mut(&mut self, cnt: usize) {
        // SAFETY: The safety condition of `Vec::advance_mut` is the
        // same as this one.
        unsafe { self.bytes.advance_mut(cnt) }
    }
    fn chunk_mut(&mut self) -> &mut UninitSlice {
        self.bytes.chunk_mut()
    }
}

#[cfg(test)]
mod tests {
    use crate::{Bytes, BytesView};
    use bytes::BufMut;

    #[test]
    #[should_panic]
    fn buf_mut_advance_mut_out_of_bounds() {
        let mut bytes: Bytes<8> = Bytes::new();
        unsafe { bytes.advance_mut(9) };
    }

    #[test]
    fn buf_mut_remaining_mut() {
        let mut bytes: Bytes<8> = Bytes::new();
        assert_eq!(bytes.remaining_mut(), 8);
        bytes.push(42).unwrap();
        assert_eq!(bytes.remaining_mut(), 7);
    }

    #[test]
    fn buf_mut_chunk_mut() {
        let mut bytes: Bytes<8> = Bytes::new();
        assert_eq!(bytes.chunk_mut().len(), 8);
        unsafe { bytes.advance_mut(1) };
        assert_eq!(bytes.chunk_mut().len(), 7);
    }

    #[test]
    #[should_panic]
    fn view_buf_mut_advance_mut_out_of_bounds() {
        let mut bytes: Bytes<8> = Bytes::new();
        let bytes: &mut BytesView = &mut bytes;
        unsafe { bytes.advance_mut(9) };
    }

    #[test]
    fn view_buf_mut_remaining_mut() {
        let mut bytes: Bytes<8> = Bytes::new();
        let bytes: &mut BytesView = &mut bytes;
        assert_eq!(bytes.remaining_mut(), 8);
        bytes.push(42).unwrap();
        assert_eq!(bytes.remaining_mut(), 7);
    }

    #[test]
    fn view_buf_mut_chunk_mut() {
        let mut bytes: Bytes<8> = Bytes::new();
        let bytes: &mut BytesView = &mut bytes;
        assert_eq!(bytes.chunk_mut().len(), 8);
        unsafe { bytes.advance_mut(1) };
        assert_eq!(bytes.chunk_mut().len(), 7);
    }

    #[test]
    fn advance_mut() {
        let mut bytes: Bytes<8> = Bytes::new();
        bytes.put_slice(b"abc");
        bytes.put_slice(b"de");
        assert_eq!(bytes, b"abcde");
    }
}
