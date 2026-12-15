# Counting exterior entries from two block spectra

`realDiagonalStrings r b t` consists of two descending strings of length `r`, with heads `b + t` and `b − t` and step one. `realDiagonalStrings_block` identifies the result of taking real parts in `realSegmentBlockSpectrum` and adding `realDiagonalPadding`. The padding duplicates the sole string of a character and is empty for a rank-two discrete series. The proof writes each complex string as a list and maps real parts term by term.

`RealDiagonalWeightSpectrum` describes a possible real multiset by adding antitone corrections `w` and `v` to the two strings. The first is bounded below by `−m` and the second above by `m`. The sum of the negative parts of both corrections is at most the dual count `D`, and the sum of all corrections is the ordinary count `P` minus `D`. These constraints model weights of exterior tensors restricted to one block. The lemma assumes such descriptions of both spectra.

`RealDiagonalWeightSpectrumStatement` considers positive lengths `r,s`, real heads centered at `b,b'` and parameters `0 ≤ u ≤ t` with `|b − b'| ≤ t − u`. Raise `t` by the natural number `m`. Suppose the ordinary and dual counts each total `r m` across the two blocks. If the corrected spectra together equal the original four strings, the counts in the second block both vanish.

`realDiagonalWeightSpectrum` adds the count identities and bounds to apply `realSegmentTranslationWeights` with second shift zero. The first correction is constantly `−m`, so it consumes the full dual count. Both corrections on the second block vanish, so its ordinary count equals its dual count.
