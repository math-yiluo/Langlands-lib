# Polynomial highest weight action in coordinates

`hwMatrix` is the matrix of right translation by universal matrices in the
rational basis of the Lie span. The column coordinates are extracted using
the Fischer Gram inverse. To check the column expansion
`subst_univMatrix_basisPolyS`, specialize the universal matrix entries to
arbitrary rational entries, where right translation preserves the span by
`subst_mem_lieSpan`. Over the infinite field \(\mathbb Q\), equality at all
these points implies polynomial equality.

Specializing the universal identity into any commutative \(\mathbb Q\)-algebra
gives `hwEval`. The formula `subst_basisPolyS` identifies its action with right
translation. The identities `hwEval_one`, `hwEval_mul` and `hwEval_map` express
the unit, multiplication and scalar functoriality. The matching derivation in
coordinates is `hwLie`, with `hwEval_one_add_smul` exhibiting it as the linear
term for square-zero parameters.

The vector `hwVector` is the coordinate vector of the product of leading
minors. Evaluation of the minors at the identity proves it is nonzero and
`hwDim_pos` gives positive dimension. In `hwEval_mulVec_hwVector` upper
triangular matrices act on this vector by the diagonal character with
exponents `hwWeight`. Every polynomial in the Lie span is homogeneous of
degree `hwDegree`, so `hwEval_smul_one` gives the scalar action on the whole
space.
