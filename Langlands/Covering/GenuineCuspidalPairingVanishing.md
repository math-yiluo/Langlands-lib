# Vanishing of the cuspidal pairing of a Borel Eisenstein series on a cover

Module `Langlands.Covering.GenuineCuspidalPairingVanishing`, namespace
`Langlands.Covering.GenuineAutomorphic`.

On a central cover `E` of `GL_r(𝔸_K)`, the module proves that the Borel Eisenstein series of a
function `Φ` that is left invariant under the lifted rational Borel subgroup and under a lift of the
adelic upper unitriangular group is orthogonal to the pseudo-Eisenstein series of a function `χ`
along `P` whose average along one block radical vanishes, provided the norm sum of the Borel
Eisenstein series is finite everywhere and the product of the two absolute majorants has finite
integral over a fundamental domain of `σ(GL_r(K))`. The proof is a derived application of the
Bruhat reindexing of Mœglin–Waldspurger II.1.7 (printed p. 92, (1)–(2): the rational Bruhat
decomposition `GL_r(K) = ⊔_w B(K) w P(K)` with minimal representatives): after unfolding `θ`, the
pairing splits into one orbit integral for each double coset, and each orbit integral factors,
by the cut-pattern integration of `Langlands.Covering.GenuineCuspidalOrbitVanishing`, through the
average of `χ` along a block radical, which vanishes (`setIntegral_orbitTerm_eq_zero`).

## Setting

The setting of `setIntegral_orbitSum_eq_zero` and `setIntegral_genuineEisensteinSeries_mul_eq_zero`
(section `Pairing`): a number field `K` with `𝔸_K / K` compact, a second countable topological
group `E` with the Borel σ-algebra and measurable multiplication (`MeasurableMul₂ E`),
`p : E →* GL_r(𝔸_K)` with central kernel killed by `n > 0`, an injective lift
`s = σ : GL_r(K) →* E` with discrete image,
`U : UnipotentLiftFamily p s`, a continuous lift `l` of the adelic upper unitriangular group
agreeing with `σ` on rational points and with the lifted block radicals, a covolume-one Haar
measure `μA` on `𝔸_K`, and a left-invariant s-finite measure `μ` on `E`.

Here `genuineEisensteinSeries s B f g = ∑_{γ ∈ P_B(K) \ GL_r(K)} f (σ(γ) g)`, the sum over
`RationalParabolicCosets K B` with the chosen representatives `Quotient.out`.

## Definitions

- `OrbitCosets K P w`: the right cosets of `P(K) ∩ w⁻¹ B(K) w` in `P(K)`, for the permutation
  matrix of `w`.

## Results

- `countable_rationalGL`: `GL_r(K)` is countable; `countable_map_rational`: so are the images
  under `σ` of its subgroups.
- `tsum_enorm_rational_mul`: if `f` is left invariant under `σ(P_B(K))`, then
  `g ↦ ∑_{γ ∈ P_B(K) \ GL_r(K)} ‖f (σ(γ) g)‖` is left invariant under `σ(GL_r(K))`.
- `setIntegral_orbitSum_eq_zero`: with `Φ`, `χ` as in `setIntegral_orbitTerm_eq_zero`, let `D_P`
  be a fundamental domain of `σ(P(K))` and `w` increasing on the blocks of `P`. If
  `∫_{D_P} ∑_δ ‖Φ (σ(w) σ(δ) g) χ (σ(δ) g)‖ dμ < ∞`, the sum over `δ ∈ OrbitCosets K P w`, then
  `g ↦ ∑_δ Φ (σ(w) σ(δ) g) χ (σ(δ) g)` is integrable on `D_P` with integral zero.
- `setIntegral_genuineEisensteinSeries_mul_eq_zero` (**vanishing of the cuspidal pairing**): let
  `F₀` be a fundamental domain of `σ(GL_r(K))`, `P` a block shape, `Φ` continuous and left invariant
  under `σ(B(K))` and the image of `l`, and `χ` continuous, left invariant under `σ(P(K))` and
  under the `U.lift h X` lying over the unipotent radical of `P`, with
  `blockUnipotentAverage (U.lift h) χ = 0` for some `h : a + b = r`. Suppose that the majorant
  `M_Φ(g) = ∑_{γ ∈ B(K) \ GL_r(K)} ‖Φ (σ(γ) g)‖` is finite for every `g` and that
  `∫_{F₀} M_Φ(g) · ∑_{δ ∈ P(K) \ GL_r(K)} ‖χ (σ(δ) g)‖ dμ < ∞`. Then, for the Borel Eisenstein
  series `φ = genuineEisensteinSeries s (singletons r) Φ` and the pseudo-Eisenstein series
  `θ = genuineEisensteinSeries s P χ`, the product `φ θ` is integrable on `F₀` and
  `∫_{F₀} φ θ dμ = 0`.

## Proofs

`setIntegral_orbitSum_eq_zero`. Let `D_w` be a measurable strict fundamental domain of the
countable discrete subgroup `σ(P(K) ∩ w⁻¹ B(K) w)`
(`LeftCosetSpace.exists_measurable_fundamentalDomain`).
The products of `σ(P(K) ∩ w⁻¹ B(K) w)` with the representatives `σ(δ̄)` enumerate `σ(P(K))` without
repetition (`bijective_mul_out`, `bijective_repProduct_map`). Since `g ↦ Φ (σ(w) g) χ(g)` is left
invariant under the lifted stabilizer (`orbitTerm_liftedStabilizer_mul`), `setIntegral_tsum_rep_eq`
unfolds the integral over `D_P` into its integral over `D_w`, which vanishes by
`setIntegral_orbitTerm_eq_zero`. Integrability on `D_P` comes from the finiteness hypothesis.

`setIntegral_genuineEisensteinSeries_mul_eq_zero`.

1. *Bounds.* `M_Φ` is measurable and left `σ(GL_r(K))`-invariant (`tsum_enorm_rational_mul`), and
   so is `φ`; `‖φ‖ ≤ M_Φ` and `‖θ(g)‖ ≤ ∑_δ ‖χ (σ(δ) g)‖`. Hence `φ θ` is integrable on `F₀`.
2. *Unfolding `θ`.* Let `D_P` be a measurable strict fundamental domain of `σ(P(K))`. The products
   of `σ(P(K))` with the representatives of `P(K) \ GL_r(K)` enumerate `σ(GL_r(K))`
   (`bijective_repProduct_map`). By `setLIntegral_tsum_rep_eq`,
   `∫_{D_P} ‖χ‖ M_Φ dμ = ∫_{F₀} M_Φ · ∑_δ ‖χ (σ(δ) ·)‖ dμ < ∞`, and by `setIntegral_tsum_rep_eq`
   applied to `φ χ`, using `φ(σ(δ) g) = φ(g)`, `∫_{F₀} φ θ dμ = ∫_{D_P} φ χ dμ`.
3. *Bruhat orbits.* The double cosets `B(K) γ P(K)` are finite in number, since
   `orbitPermutation P` is injective on them. With the representatives
   `permutation r K (orbitPermutation P O)`, `bijective_cosetOrbitMap` identifies
   `B(K) \ GL_r(K)` with the pairs `(O, δ)`, `δ ∈ OrbitCosets K P (orbitPermutation P O)`. Since
   `Φ` is left `σ(B(K))`-invariant, the term of `φ` at the coset of `(O, δ)` is
   `Φ (σ(w_O) σ(δ̄) g)`, so `φ(g) χ(g) = ∑_O ∑_δ Φ (σ(w_O) σ(δ̄) g) χ (σ(δ̄) g)`, using the
   `σ(P(K))`-invariance of `χ`.
4. *Each orbit vanishes.* The finiteness of step 2 dominates the finiteness hypothesis of
   `setIntegral_orbitSum_eq_zero` for every `O`; that theorem makes each orbit sum integrable on
   `D_P` with integral zero, and the integral of the finite sum over `O` is zero.
