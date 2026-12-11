# Descent of regular orbital integrals to a standard Levi

Let `C` be a similitude model over a nonarchimedean local field `F` of characteristic zero,
with `G = C.G`. Fix a standard Levi shape `P` with Levi `M`, parabolic radical `N` and
hyperspecial subgroup `K`. Let `γ ∈ M` be regular semisimple in `G`, and let `f` be a
Schwartz–Bruhat function on `G` with normalized constant term

`f_P(m) = δ_P(m)^{1/2} ∫_N ∫_K f(k⁻¹ m u k) dk du`

(`SimilitudeModel.normalizedConstantTerm` with the identity twist). This module proves the
descent formula [Labesse, Astérisque 257 (1999), pp. 90–91]

`O_γ(f) = |D_{G/M}(γ)|^{-1/2} O^M_γ(f_P)`,

where `|D_{G/M}(γ)|` is `C.relativeDiscriminantAbs P γ`, and the two orbital integrals are taken
for compatible quotient measures on `Z_G(γ) \ G` and `Z_M(γ) \ M`. These quotient measures are
formed from the volume-one Haar measures `C.normalizedHaar` and `C.leviHaar P` and from Haar
measures on the two centralizers that have the same image in `G`.

## Results

- `mem_standardLevi_of_map_twistedCentralizer_eq`, `mem_twistedCentralizer_standardLevi_iff`
  and `standardLeviCentralizerEquiv`: when the image of `Z_M(γ)` in `G` is `Z_G(γ)`, the
  inclusion of `M` identifies the two centralizers as topological groups.
  `standardLeviInclusion` is the inclusion of `M` into `G` as a continuous homomorphism.
- `orbitalIntegral_eq_inv_sqrt_mul_normalizedConstantTerm`: the descent formula for a
  similitude model `C` over `F`. It also proves that both orbit functions are integrable. Its
  hypotheses are: a unit `y` of `F` whose powers tend to zero in `C`; a nontrivial coefficient
  conjugation; finite dimensionality of the matrix algebra over `F`; and the equality of the
  images of the two centralizer measures in `G`. The module
  `Langlands.BaseChange.Unitary.SimilitudeOrbitalDescent` derives
  `UnramifiedSimilitudeConstantTermDescent` from it.

## The proof

1. **Quotient measure in Iwasawa coordinates.** The volume-one Haar measure of `G` is the
   image of the product of the measures of `M`, `N` and `K` under `(m, u, k) ↦ m u k`
   (`normalizedHaar_eq_map_iwasawaMul`). By
   `QuotientIntegration.quotientMeasure_eq_smul_map_product`, the quotient measure on
   `Z_G(γ) \ G` is then the image of the product of the quotient measure on `Z_M(γ) \ M` with
   the measure on `N × K`, under `(Z_M(γ) m, (u, k)) ↦ Z_G(γ) m u k`. The Haar measures of the
   two centralizers correspond under `standardLeviCentralizerEquiv`. This follows from the
   hypothesis on their images in `G`, because the inclusion of the closed subgroup `Z_G(γ)`
   is a measurable embedding.
2. **Integrability on `G`.** The orbit function of `f` is integrable for the quotient measure
   (`integrable_orbitFunction`, which uses that the conjugacy class of `γ` is closed). Its
   pull-back to the product is therefore integrable as well.
3. **The fibre integrals.** Fix `a ∈ M` and put `x = a⁻¹ γ a`. For `u ∈ N` and `k ∈ K`,
   `(a u k)⁻¹ γ (a u k) = k⁻¹ x τ(u) k`, where `τ(u) = (x⁻¹ u x)⁻¹ u`. The invertibility of
   `1 - Ad(x⁻¹)` on every layer is `det_id_sub_layerConj_conj` combined with
   `det_id_sub_layerConj_ne_zero` at `γ`. Given it, `τ` maps the Haar measure of `N` to
   `J(x)⁻¹` times itself (`map_twistedConjugationMap_parabolicRadical`). The fibre integral
   over `N × K` at the coset of `a` is therefore `J(x)⁻¹ δ_P(x)^{-1/2} f_P(x)`. Here the
   integral over `K` for `C.compactHaar` is the integral over `K` for the Haar measure of `G`
   (`integral_compactHaar`). By `parabolicModulus_eq_layerModulus`,
   `relativeDiscriminantAbs_eq_mul` and `relativeDiscriminantAbs_conj`,
   `|D_{G/M}(γ)| = |D_{G/M}(x)| = δ_P(x) J(x)²`. Both factors are nonzero because the
   discriminant is positive. So the fibre integral is `|D_{G/M}(γ)|^{-1/2}` times the orbit
   function of `f_P` at the coset of `a`.
4. **Conclusion.** By Fubini, the function on `Z_M(γ) \ M` given by the fibre integrals is
   integrable. It equals the orbit function of `f_P` almost everywhere, up to the nonzero
   constant `|D_{G/M}(γ)|^{-1/2}`, so that orbit function is integrable too. Integrating the
   fibre identity gives the descent formula.
