# A conjugator height bound in terms of the split eigenvalue gaps

The field is a normed field with ultrametric distance and matrices are indexed by a nonempty finite type of size `n`; the estimate fails over the real numbers. For a diagonal matrix with distinct entries `a i`, the Lagrange basis polynomial at `a i` gives the diagonal projector onto coordinate `i`. Polynomial evaluation commutes with matrix conjugation, so evaluating the same polynomial on a conjugate gives its corresponding rank-one projection. Each factor in that polynomial has entry norm at most `R / δ` when the eigenvalues and the conjugated matrix are bounded by `R ≥ 1` and the distinct eigenvalue gaps are bounded below by `δ > 0`. The entry norm is submultiplicative over an ultrametric field.

`splitCartanConjugatorHeight` proves `SplitCartanConjugatorHeightStatement F ι` by applying `diagonalConjugatorBound` to these projections. It chooses a conjugator with matrix-and-inverse size at most `max 1 ((R / δ) ^ (n - 1))`. This gives a split matrix estimate of the form used to control representatives in Harish-Chandra, *Harmonic Analysis on Reductive p-adic Groups*, Part VIII §2, Theorem 18.

`SplitCartanConjugatorHeightProperty` gives the underlying proposition before the additional typeclass hypotheses of `SplitCartanConjugatorHeightStatement` are imposed.
