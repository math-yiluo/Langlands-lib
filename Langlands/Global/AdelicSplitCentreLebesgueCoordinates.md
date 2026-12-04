# Lebesgue coordinates on the split centre and integration over `Γ \ G(𝔸)`

Module `Langlands.Global.AdelicSplitCentreLebesgueCoordinates`, namespace
`Langlands.Global.SplitCentreCoordinates`.

## Purpose

Let `G` be a connected reductive group over a number field `F`, `i : T → G` a maximal split torus,
and `𝔞_G ⊆ 𝔞_0` the space of real cocharacters annihilated by all relative roots
(`relativeCentralDirections i`). Lapid (*On Arthur's asymptotic inner product formula of truncated
Eisenstein series*, 2011, §2, p.311) writes `G(𝔸) = G(𝔸)¹ × A_G` and normalizes the Haar measure
of `G(𝔸)¹` through a Haar measure of `A_G ≅ 𝔞_G`. The Library expresses this normalization, for
instance in `LocalTruncatedEisensteinInnerProductStatement`, by a basis of `𝔞_G`, a Haar measure
`μ₁` of `G(𝔸)¹` and a function `s : ℝ^m → G(𝔸)` such that

* `log |χ(s(y))| = ⟨χ|_T, ∑_r y_r b_r⟩` for every rational character `χ` of `G`, and
* `∫_{G(𝔸)} φ = ∫_{ℝ^m} ∫_{G(𝔸)¹} φ(x s(y)) dμ₁(x) dy` for every compactly supported continuous
  `φ`.

The function `s` is arbitrary, in particular it need not be measurable. This module replaces it by
a continuous central section and derives an integration formula on quotients `Γ \ G(𝔸)`. The
statements are internal; the construction of the section is the one in the proof of the Library
theorem `Langlands.Global.wavePacketCentreCoordinates`, which treats the canonical split
component and the quotient by `G(F)`.

Throughout, `a : A → G` is a split component of `G` (`IsSplitComponent a`), `f : A → T` a
monomorphism with `f ≫ i = a`, `b` a basis of `𝔞_G` indexed by `Fin m`, and `e` an isomorphism of
`A` with a split torus.

## The chart of the positive points

* `chart hG ha hT f hf b e : Multiplicative (Fin m → ℝ) ≃ₜ* A(𝔸)^+` is the isomorphism of
  topological groups from `ℝ^m` to the positive points of `A` (`intrinsicSubgroup F A`) obtained
  from the coordinates of `b`, the identification of the real cocharacters of `A` with `𝔞_G`
  (`IsSplitComponent.cocharacterEquivCentralDirections`), the functional of a real cocharacter
  (`cocharacterFunctionalEquiv`) and the logarithm of positive points (`positiveLogEquiv`).
* `chart_log`: the logarithm in `T` of the image under `f` of `chart(y)` is the functional of the
  real cocharacter `∑_r y_r b_r`.

## Central points

* `centralPoint … y` is the image `z(y)` of `chart(y)` in `G(𝔸)`; `continuous_centralPoint`,
  `centralPoint_commute` (`z(y)` commutes with every point of `G(𝔸)`, the split component being
  central).
* `characterLog_centralPoint`: `log |χ(z(y))| = ⟨χ|_T, ∑_r y_r b_r⟩` for every rational character
  `χ` of `G` (`characterLog_map` and `chart_log`).
* `mul_inv_centralPoint_mem_normOne`: if `log |χ(g)| = ⟨χ|_T, ∑_r y_r b_r⟩` for all `χ`, then
  `g z(y)⁻¹ ∈ G(𝔸)¹`.

## The Haar measure of `G(𝔸)` in the coordinates `G(𝔸)¹ × ℝ^m`

Here `hres` is the injectivity of the restriction of characters `X^*(G) → X^*(A)`, whose image is
assumed of finite index, as for the decomposition `G(𝔸) = A(𝔸)^+ × G(𝔸)¹`
(`PositiveRealTorus.normOneDecomposition`).

* `normOneCentralHomeomorph`: the homeomorphism `G(𝔸)¹ × ℝ^m ≅ G(𝔸)`, `(n, y) ↦ n z(y)`
  (`normOneCentralHomeomorph_apply`), composed of `chart` and `normOneDecomposition`.
* `centralCoordinate … g ∈ ℝ^m` is the second coordinate of `g` for this homeomorphism;
  `continuous_centralCoordinate`; `centralCoordinate_mul_centralPoint`: `Y(n z(y)) = y` for
  `n ∈ G(𝔸)¹`; `centralCoordinate_eq_of_characterLog`: `Y(g) = y` whenever
  `log |χ(g)| = ⟨χ|_T, ∑_r y_r b_r⟩` for all `χ`.
* `map_normOne_mul_centralPoint`. Let `μ₁` be a Haar measure of `G(𝔸)¹` and `s` a function with
  the two properties above. Then the Haar measure `Measure.haar` of `G(𝔸)` is the image of
  `μ₁ × dy` under `(n, y) ↦ n z(y)`.
  Proof: for a real compactly supported continuous `g`, the hypothesis gives
  `∫ g = ∫_y ∫_x g(x s(y)) dμ₁ dy`. For each `y`, `s(y) = n_y z(y)` with `n_y ∈ G(𝔸)¹`
  (`mul_inv_centralPoint_mem_normOne`), and `μ₁` is right invariant (Library theorem
  `normOneHaarRightInvariant`), so the inner integral is `∫_x g(x z(y)) dμ₁`. By Fubini's theorem
  the right side is the integral of `g` for the image measure, which is finite on compact sets
  because the map is a homeomorphism; two such measures with the same integrals of compactly
  supported continuous functions are equal
  (`Measure.ext_of_integral_eq_on_compactlySupported`).
* `integrable_integral_quotient_iff_normOne`. With `μ₁` and `s` as above, let `Γ'` be a discrete
  subgroup of `G(𝔸)¹` whose image `Γ` in `G(𝔸)` is discrete. Let `Φ` be a measurable function on
  `G(𝔸)`, left invariant under `Γ`, `F` a measurable function on `G(𝔸)¹`, left invariant under
  `Γ'`, and `θ` a function on `ℝ^m` with `∫ θ = 1`, such that `Φ(n z(y)) = F(n) θ(y)` for all
  `n ∈ G(𝔸)¹` and `y`. Then `Φ` is integrable on `Γ \ G(𝔸)` for the quotient of the Haar measure
  if and only if `F` is integrable on `Γ' \ G(𝔸)¹` for the quotient of `μ₁`, and

  `∫_{Γ \ G(𝔸)} Φ = ∫_{Γ' \ G(𝔸)¹} F dμ₁`.

  Proof: by the previous theorem and `LeftCosetSpace.discreteQuotientMeasure_map_mul_prod` (module
  `Langlands.Global.LeftCosetCompactFactorUnfolding`), the quotient measure on `Γ \ G(𝔸)` is the
  image under `(n, y) ↦ Γ n z(y)` of the product of `μ₁`, restricted to the chosen fundamental
  domain of `Γ'`, and Lebesgue measure. On this product the function is `F(n) θ(y)`, whose
  integral is `∫ F · ∫ θ`; it is integrable if and only if `F` is, because `∫ θ ≠ 0`
  (`InducedInnerProductIntegrable.integrable_of_integrable_mul_prod`, module
  `Langlands.Global.AdelicLeviQuotientWeightProportionality`).
