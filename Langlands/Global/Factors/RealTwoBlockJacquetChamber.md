# The two-block Jacquet integral in the full chamber

Module `Langlands.Global.Factors.RealTwoBlockJacquetChamber`, namespace
`Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock`. It states no `Prop`-valued
statement. Its main result is `canonicalJacquetFamily_twisted_eq_integral`, the identity between the
continued Borel Jacquet functional of `GL_N(ℝ)` and the two-block Jacquet integral. It holds when all
exponents lie in the strict chambers.

## Standard sections on the parabolic

- `standardSection_upperUnipotent_mul`: standard sections are left invariant under the upper
  unipotent group (`alpha_unipotent_mul`, `kpart_upper_mul`).
- `standardSection_leviEmbedding_mul`: for a Levi element `x`,
  `F(diag(x) g) = F(diag(x · leviOf g) · kpart g)` for every standard section `F`. Write
  `bpart g = v · diag(leviOf g)` with `v` in the unipotent radical
  (`BlockShape.decomposition`). The conjugate of `v` by `diag(x)` is again in the radical, which is
  normal, and the radical lies in the upper unipotent group
  (`BlockShape.unipotentSubgroup_le_upperUnipotent`).

## The kernel on the block chart

- `cellPoint X = w u'(X)` for rectangle coordinates `X`. `levi₁Of g`, `levi₂Of g` are the two blocks
  of `leviOf g`. `leviPair_levi₁Of_levi₂Of` reassembles them, and `leviPair_mul_leviOf` gives
  `diag(A, B) · leviOf g = diag(A · levi₁Of g, B · levi₂Of g)`.
- `chartRectangle_last`: the last row of `u₂ X` is the last row of `X`.
- `additiveJacquetKernel_shearChart`: at the chart point `((u₂, u₁), u₂ X)`, the Jacquet kernel of `F`
  at the identity is `leviJacquetKernel F (kpart(w u'(X))) (leviOf(w u'(X))) (u₁, u₂) · ψ_a(X_(t,0))`.
  This combines `weylLong_mul_blockChart`, `standardSection_leviEmbedding_mul` and
  `standardCharacter_blockChart`.
- `integral_shearChart_inner`: for `ζ₁`, `ζ₂` in the chambers, the inner integral over the two blocks
  is `halfModulusExp · leviMap a p₁ p₂ ζ₁ ζ₂ (profileSlice φ (kpart(w u'(X)))) (leviOf(w u'(X))) · ψ_a(X_(t,0))`
  (`leviJacquetKernel_integral`).
- `canonicalJacquetFamily_eq_integral`: suppose also `blockCat ζ₁ ζ₂` lies in the chamber of `GL_N`.
  Then `canonicalJacquetFamily a hφ (blockCat ζ₁ ζ₂) 1` is the integral of that function over
  `rectMeasure r t a`. Here the continued functional is the convergent Jacquet integral
  (`canonicalJacquetFamily_agrees`), and `integral_upperStepHaar_eq_shearChart` applies.

## Shifting the exponents by constants

- `standardSection_add_const`: `standardSection (z + c) ψ g = |det g|^c · standardSection z ψ g`
  (`sum_alpha`).
- `mem_realSpectralChamber_add_const`: the chamber is invariant under constant shifts.
- `blockMap_add_const`, `leviMap_add_const`: in the chambers, shifting the block exponents by `c₁`,
  `c₂` multiplies the Levi coefficient at `(m₁, m₂)` by `|det m₁|^(c₁) |det m₂|^(c₂)`. The Jacquet
  integral preserves `|det|` (`abs_det_weylLong_mul`).

## The chamber identity

- `conj_realScaledCharacter`: `conj ψ_a(x) = ψ_(-a)(x)`.
- `superdiagonal_openCellUnipotent`: the superdiagonal sum of `u'(Y)` is `Y_(t,0)`.
- `jacquetIntegrand_eq`: `jacquetIntegrand ℝ r t ψ f s (X) = f(w u'(X)) H(w u'(X))^s conj ψ(X_(t,0))`.
- `abs_det_ne_zero`, `log_leviModulus_leviOf`:
  `log δ_P(leviOf g) = (t+1) log|det m₁| - (r+1) log|det m₂|`.
- `chamberIntegrand_eq`: the shifted exponents are `ζ₁ + s(t+1)/N` and `ζ₂ - s(r+1)/N`. Their half
  modulus times the Levi coefficient is `twoBlockSection a p₁ p₂ ζ₁ ζ₂ φ g · H(g)^s`, because
  `|det m₁|^(s(t+1)/N) |det m₂|^(-s(r+1)/N) = δ_P(m)^(s/N)`.
- `canonicalJacquetFamily_twisted_eq_integral`: let `ζ₁`, `ζ₂` lie in the chambers, and let
  `twistedExponents ζ₁ ζ₂ s` lie in the chamber of `GL_N`. Then

  `canonicalJacquetFamily a hφ (twistedExponents ζ₁ ζ₂ s) 1 = ∫ jacquetIntegrand ℝ r t ψ_(-a) (twoBlockSection a p₁ p₂ ζ₁ ζ₂ φ) s (X) d(rectMeasure r t a)(X)`.

The factorization of the full Jacquet integral through the Levi Jacquet integral is a direct
calculation in `GL_N`: the measure-preserving chart of `RealTwoBlockJacquetUnipotent`, the Weyl
identity `weylLong_mul_blockChart`, and Fubini. It is internal to the formalization. Shahidi,
*Whittaker models for real groups*, Duke Math. J. 47 (1980), p. 121 (PDF p. 23), uses normalized
induction in stages and analytic continuation for the induced Levi intertwining operator in Lemma 3.1.
Corollary 3.2 on the same page composes the principal-series Whittaker functional with the induced
embedding. The convergence of the local integral for `Re s` large and its agreement with the continued
functional are the facts used in Shahidi, *On certain L-functions*, Amer. J. Math. 103 (1981), proof
of Theorem 5.1, p. 352 (PDF p. 57).
