# A sum of squares from an arbitrary Casimir form

Let `B` be a `CasimirForm` on `𝔤`. In the orthogonal splitting
`𝔤 = 𝔨 ⊕ 𝔨^⊥`, the forms `-B|𝔨` and `B|𝔨^⊥` are positive definite.
The definitions `compactBasis` and `horizontalBasis` use the real inner
product space construction and `stdOrthonormalBasis` for these two forms.

Write `C_K` for `compactCasimir`, the sum of the squares of the compact
basis generators in `U(𝔤_ℂ)`. Write `Q` for `horizontalSquareSum`, the
sum of the squares of the horizontal basis generators. For every
`B`-adapted basis defining the Casimir `Ω`, Lean proves

\[
\Omega_B = Q-C_K,\qquad \Omega_B + 2 C_K = Q+C_K .
\]

The proof uses the inverse-form expansion of `CasimirTensorInvariance`.
Given two adapted bases, expanding the second vector in each diagonal term
of the first sum and the first vector in each diagonal term of the second
sum gives the same mixed sum. Symmetry of `B` and exchange of the finite
sums identify the two expressions. Evaluating this identity on multiplication
of enveloping generators and using the product basis of the orthogonal
splitting yields the formula. Its compact block has diagonal signs `-1`
and its horizontal block has diagonal signs `1`.
