# The two-block Jacquet integral as a continued Borel Jacquet functional

Module `Langlands.Global.Factors.RealTwoBlockJacquetIdentity`, namespace
`Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock`. It states no `Prop`-valued
statement. Its main result is `exists_integral_eq_canonicalJacquetFamily`.

## Chambers and holomorphy of the twisted exponents

- `blockCat_mem_realSpectralChamber`: suppose `f` and `g` lie in their chambers and
  `Re g(0) < Re f(last)`. Then `blockCat f g` lies in the chamber of `GL_N`.
- `re_shift₁_nonneg`, `re_shift₂_nonneg`: the block shifts `s(t+1)/N`, `s(r+1)/N` have nonnegative
  real part when `Re s ≥ 0`.
- `differentiable_blockCat`, `differentiable_twistedExponents`: concatenation and twisting preserve
  holomorphic dependence on a parameter.

## The identity

`exists_integral_eq_canonicalJacquetFamily`: let `φ` be a compact profile of parity `blockCat p₁ p₂`
and `z₁`, `z₂` any block exponents. There is `σ` with the following property for `Re s > σ`. The
integrand `jacquetIntegrand ℝ r t ψ_(-a) (twoBlockSection a p₁ p₂ z₁ z₂ φ) s` is integrable for
`rectMeasure r t a`. Its integral is `canonicalJacquetFamily a hφ (twistedExponents z₁ z₂ s) 1`.

The proof deforms the internal exponents along the line `ζᵢ(w) = zᵢ + w Dᵢ`. The directions are
`D₁ i = -i` and `D₂ j = -(r + 1 + j)`. Let `A = Σ|Re z₁ i| + Σ|Re z₂ j|`. For `Re w > 2A` and
`Re s ≥ 0` the exponents `ζ₁(w)`, `ζ₂(w)` and `twistedExponents ζ₁(w) ζ₂(w) s` lie in their chambers.
In the third case, at the junction of the blocks the difference of the directions is `1` and the two
shifts add to `s`.

- `exists_jacquetIntegral_holomorphic` with radius `2A + 2` gives `σ`. For `Re s > σ` it also gives
  integrability and holomorphy of the integral `T(w)` on the disc `|w| < 2A + 2`.
- `w ↦ canonicalJacquetFamily a hφ (twistedExponents ζ₁(w) ζ₂(w) s) 1` is entire
  (`canonicalJacquetFamily_properties`).
- For `Re w > 2A` the two functions agree, by `canonicalJacquetFamily_twisted_eq_integral`. This is an
  open set meeting the disc at `w = 2A + 1`.
- The identity theorem (`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` on the disc) gives
  equality at `w = 0`, where `ζᵢ(0) = zᵢ`.

The comparison of the local integral, which converges for `Re s` large, with the continued
functional is the step used in Shahidi, *On certain L-functions*, Amer. J. Math. 103 (1981), proof of
Theorem 5.1, p. 352 (PDF p. 57). There the agreement for `Re s` large is cited from relation (3.1)
of Shahidi, *Whittaker models for real groups*, Duke Math. J. 47 (1980), p. 120 (PDF p. 22), and
the continuation from Proposition 3.2 of the 1981 paper. On p. 121 (PDF p. 23) of the 1980 paper,
Lemma 3.1 continues the induced Levi intertwining operator analytically after normalized induction in
stages, and Corollary 3.2 composes the principal-series Whittaker functional with the induced
embedding. The proof here is
different and internal: it applies the identity theorem in an auxiliary variable `w` to the direct
`GL_N` factorization of `RealTwoBlockJacquetChamber`. The deformation of the internal Levi exponents is
needed because the chamber condition of the Borel functional involves the differences of exponents
within each block, which the twist `s` does not move.
