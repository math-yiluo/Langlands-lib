# The regular set of `d'_Q` is open and dense

The module `Langlands.Endoscopy.Weighted.PrimeRegular` proves `isOpen_dense_primeRegular`: for a
root set `R`, a Levi space `a` and a face `Q`, the set `primeRegular R a Q` is open and dense in
the parameter space. This set is where none of the denominators `θ̂_Q^{Q'}` and `θ_{Q'}` in the
formula for `d'_Q` vanishes.

Supporting results:
- `linearIndependent_gramDual`: the Gram dual of an independent family is independent.
- `thetaOf_ne_zero`: `θ` of an independent family is nonzero wherever no factor vanishes. The
  Gram volume is nonzero by `gramVolume_ne_zero_iff`.
- `dense_restrictParam_ne_zero`: evaluations at nonzero vectors are nonzero on a dense set. This
  uses `dense_nonzero_forms`.
- `isOpen_dense_thetaOf`, `isOpen_dense_theta` and `isOpen_dense_thetaHat` cover the chambers
  of Levi spaces. Their simple roots are independent by `simpleRoots_independent`.
- `dense_biInter_finset_of_isOpen`: a finite intersection of open dense sets is dense.

For the factors `θ̂(Q ∩ M_{Q'})` and `θ_{Q'}`, the proof uses the face reduction of
`FaceReduction`: `Q` is a chamber of `faceSpace R a Q`, and `Q'` is a chamber of
`faceSpace R a Q'`.
