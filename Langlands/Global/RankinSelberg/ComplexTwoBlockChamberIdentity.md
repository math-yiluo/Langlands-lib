# The two-block Jacquet integral on the chambers

Module `Langlands.Global.RankinSelberg.ComplexTwoBlockChamberIdentity`, namespace
`Langlands.Global.RankinSelbergGlobal.ComplexTwoBlockChamberIdentity`. It states no `Prop`-valued
statement.

`openCell X = w u'(columnsMatrix X)`, and `H(g)^s = heightPower ℂ r t s g` is Shahidi's parabolic
height power. For a compact profile `φ` of `U(N)` of weights `join l₁ l₂`:

- `integrable_openCell_standardSection`: on the strict chamber the open-cell integrand
  `u ↦ SS(q, ψ)(w₀ u g) θ(u)` is integrable for the entry Haar measure
  (`ComplexJacquetChamberConvergence.complexJacquetOpenCellConvergence`).
- `leviEmbedding_conj_mem`, `leviModulus_leviOf_mul`, `norm_det_weylLong_mul`: conjugation by the
  Levi preserves the unipotent radical, and left multiplication of the blocks by `w D`, `w A`
  preserves `δ_P`.
- `integrand_blockElement`: writing `w u'(X) = v · m · κ̂` with `v` in the unipotent radical
  (`exists_borelPart_eq`), removing `v` by left invariance and applying the block formula
  `ComplexTwoBlockStandard.standardSection_twist_leviOf_mul` to the decomposition of `φ(· κ̂)`, the
  open-cell integrand of `GL_N` at `diag(A, D) u'(X)` equals
  `H(w u'(X))^s δ_P(m)^(1/2) ψ_(-a)(X_(t,0)) ∑_y [SS(q₂, β_y)(w A m₂) θ(A)] [SS(q₁, α_y)(w D m₁) θ(D)]`.
- `chamber_identity`: if `q₁`, `q₂` lie in the strict chambers of the blocks and
  `twistExponent q₁ q₂ s` in the strict chamber of `GL_N`, then
  `W_N[φ](twistExponent q₁ q₂ s)(1) = ∫_X f(w u'(X)) H(w u'(X))^s ψ_(-a)(X_(t,0)) dX`,
  where `W_N[φ] = canonicalJacquetFamily μ (-a) (join l₁ l₂) φ hφ`, `f = inducedSection μ a hφ q₁ q₂`
  and `dX` is `columnMeasure μ r t`. The canonical family is the open-cell integral on the chamber;
  Fubini on `N_N` (`integral_eq_integral_blockElement`) and the integrand formula reduce the inner
  integral over `(A, D)` to a sum of products of open-cell integrals of the blocks, which is
  `Λ_q[φ(· κ̂)](m)` by `leviFunctional_chamber`; with `heightPower_eq_leviPart` this is
  `f(w u'(X)) H(w u'(X))^s`.

This is the identity, for `Re s` large and exponents in the chambers, between the Jacquet integral
of the induced representation and the principal-series Jacquet integral at the twisted exponent
(Shahidi, *On certain L-functions*, Amer. J. Math. 103 (1981), proof of Theorem 5.1, p. 352: the
local archimedean integral converges absolutely for `Re s` large and coincides there with the
Whittaker functional of the principal series).
