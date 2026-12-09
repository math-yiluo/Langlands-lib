# Integration over the regular compact torus in angle coordinates

Module `Langlands.Representation.RealReductive.UnitaryCartan.TorusIntegration`.

## Setting

`G = productUnitaryGroup ι n p` is the product over `i : ι` of the unitary groups
`U(r_i, n − r_i)` with `r_i = min(p_i, n)`, inside the units of `ProductMatrices ι n`. Angles are
`θ : TorusAngles ι n = (ι × Fin n → ℝ)`, `t_θ = torusPoint ι n p θ` is the diagonal torus point
with entries `e^{iθ(i,a)}`, and `V(θ) = vandermonde ι n θ = ∏_i ∏_{a<b} (e^{iθ(i,a)} − e^{iθ(i,b)})`;
`V(θ) ≠ 0` exactly when `t_θ` is regular. The period box is
`unitaryAngleBox ι n = [0, 2π)^{ι × Fin n}` (module
`Langlands.Representation.RealReductive.UnitaryCartan.TorusSchurCompleteness`). The Weyl group
`W = UnitaryWeylGroup ι n = ι → Perm (Fin n)` acts on angles by
`permuteUnitaryAngles w θ (i, a) = θ(i, w_i a)`, with sign `unitaryWeylSign w = ∏_i sign(w_i)`.
`K_p` denotes the order of `signatureWeylSubgroup p`, the subgroup of the `w` with
`w_i a < p_i ↔ a < p_i` for all `i, a`. Throughout, `AddCircle (2π)` carries its Haar measure of
total mass `2π`, and `N = |ι|·n`.

An `OrbitMeasures ι n p μG δ c` (module `Langlands.Representation.RealReductive.UnitaryCartan`)
consists of a Haar measure `M.centralizer` on the centralizer of `δ` with trace density `c`, and a
compatible measure on the coset space; `StableClassMeasures` collects representatives of the
conjugacy classes in a stable class together with such measures, and
`M.stableOrbitalIntegral f = ∑_j O_{δ_j}(f)`.

## The period box and the Weyl action

- `torusAngleClass ι n θ`: the family of classes `θ(r) mod 2π` in `AddCircle (2π)`.
- `measurePreserving_torusAngleClass`: `torusAngleClass` maps Lebesgue measure restricted to the
  period box to the product Haar measure on `AddCircle (2π)^{ι × Fin n}`. Proof: the restricted
  measure is the product of the restrictions to `[0, 2π)`, which agree a.e. with the restrictions
  to `(0, 2π]`, and `AddCircle.measurePreserving_mk` applies in each coordinate.
- `weylIndexEquiv w`: the bijection `(i, a) ↦ (i, w_i a)` of `ι × Fin n`;
  `permuteUnitaryAnglesEquiv w`: the measurable equivalence of angles it induces, with
  `coe_permuteUnitaryAnglesEquiv` identifying it with `permuteUnitaryAngles w`.
- `measurePreserving_permuteUnitaryAngles w`: the Weyl permutations preserve Lebesgue measure
  (`volume_measurePreserving_piCongrLeft`).
- `permuteUnitaryAngles_mem_unitaryAngleBox_iff`, `preimage_permuteUnitaryAngles_unitaryAngleBox`:
  the period box is stable under the Weyl permutations.
- `eq_of_torusPoint_eq_of_mem_unitaryAngleBox p`: two angle families in the period box with the
  same torus point are equal, since `e^{ix}` is injective on `[0, 2π)`.
- `exists_mem_unitaryAngleBox_torusAngleClass x`: every family of classes modulo `2π` has a
  representative in the period box (`AddCircle.equivIco`).
- `unitaryWeylSign_mul`: the sign is multiplicative.
- `unitaryWeylAlternatingSum_permute Φ w θ`: for a family `Φ` not depending on the Weyl element,
  the alternating sum `A(θ) = ∑_v sign(v)⁻¹ Φ(vθ)` (`unitaryWeylAlternatingSum`, module
  `UnitaryCartan.StableLimitReduction`) satisfies `A(wθ) = sign(w) A(θ)`, by reindexing the sum
  by `v ↦ w v`.

## The stable orbital integral on the diagonal torus

- `torusStableOrbital p μG c f θ = (K_p V(θ))⁻¹ ∑_w sign(w)⁻¹ V(wθ) I(wθ) / (c (2π)^N)`, where
  `I(θ) = torusOrbitGroupIntegral μG f θ = ∫_G f(g⁻¹ t_θ g) dμG` (module
  `UnitaryRegularOrbitalIntegral`); in Lean it is `(K_p V(θ))⁻¹` times the alternating sum of
  `unitaryNormalizedOrbital μG c f` (module `UnitaryNormalizedOrbital`). It is defined for all
  angles (with value `0` where `V(θ) = 0`).
- `card_signatureWeylSubgroup_ne_zero p`: `K_p ≠ 0`.
- `torusStableOrbital_eq p hc hf hθ M`: for `μG` left invariant, `0 < c`, a test function `f`,
  `V(θ) ≠ 0` and any `M : StableClassMeasures ι n p μG t_θ c`,
  `torusStableOrbital p μG c f θ = M.stableOrbitalIntegral f`.
  Proof: by `unitaryNormalizedOrbital_eq`, `V(θ) I(θ) / (c(2π)^N) = V(θ) O_{t_θ}(f)` for every
  orbit measure of density `c` at the regular point `t_θ`. Each representative of the stable class
  is conjugate to some `t_{wθ}` (`exists_isConj_permuteUnitaryAngles`) and every `t_{wθ}` is
  conjugate to some representative; `sum_unitaryWeyl_weighted` (module
  `UnitaryCartan.StableLimitReduction`) groups the Weyl sum by representatives, and with
  `V(wθ) = sign(w) V(θ)` (`vandermonde_permuteUnitaryAngles`) and `weylRatio = 1` at regular
  angles each representative contributes `K_p V(θ) O_{δ_j}(f)`. Dividing by `K_p V(θ)` gives the
  claim.
- `torusStableOrbital_permute`: `torusStableOrbital` is invariant under the Weyl permutations,
  since both the alternating sum and `V` change by `sign(w)`.
- `contDiffOn_torusStableOrbital p c hf`: for `μG` finite on compact sets and a test function
  `f`, `torusStableOrbital` is smooth on `{θ | V(θ) ≠ 0}`, by `contDiffOn_unitaryNormalizedOrbital`,
  the linearity of the Weyl permutations and the smoothness of `V`.
- `torusStableOrbital_congr`: `torusStableOrbital` depends only on the points `e^{iθ(r)}`, because
  `V` and `t_θ` do.

## Centralizer integrals in angle coordinates

Here `θ₀` is regular, so the centralizer of `t_{θ₀}` is the diagonal torus and
`torusCoordinates ι n p θ₀ : AddCircle (2π)^{ι × Fin n} → centralizer` is the homeomorphic group
isomorphism `x ↦ diag(e^{ix})` (module `UnitaryTorusMass`).

- `torusCoordinates_torusAngleClass p θ₀ θ`: the image of `torusAngleClass θ` is `t_θ`.
- `OrbitMeasures.centralizer_eq_smul_map_torusCoordinates p hθ M`: for `V(θ) ≠ 0` and
  `M : OrbitMeasures ι n p μG t_θ c`,
  `M.centralizer = c · (torusCoordinates)_* (Haar measure of AddCircle (2π)^{ι × Fin n})`.
  Proof: the push-forward is a finite left-invariant measure on the compact group, so it is a
  multiple `s · M.centralizer` (`isMulLeftInvariant_eq_smul`); its total mass is `(2π)^N`, and
  that of `M.centralizer` is `c (2π)^N` (`OrbitMeasures.centralizer_univ_torusPoint`) with
  `c > 0`, so `s c = 1`.
- `OrbitMeasures.integral_centralizer_eq_setIntegral_unitaryAngleBox p hθ₀ M hF`: for
  `V(θ₀) ≠ 0` and `F` a.e. strongly measurable for `M.centralizer`,
  `∫ F dM.centralizer = c ∫_{[0,2π)^{ι × Fin n}} F(t_θ) dθ`, where `t_θ` is viewed in the
  centralizer as `torusCoordinates θ₀ (torusAngleClass θ)`. Proof: the previous item and
  `measurePreserving_torusAngleClass`, with `integral_map` twice.
- `OrbitMeasures.integrableOn_unitaryAngleBox_of_integrable p hθ₀ M hF`: if `F` is integrable for
  `M.centralizer`, then `θ ↦ F(t_θ)` is integrable on the period box, by the same two changes of
  measure.

## Weyl symmetrization

- `integrableOn_and_setIntegral_eq_card_mul hΦ huniq hint`: let `Φ` be a complex function of the
  angles with `Φ(wθ) = Φ(θ)` for all `w, θ`, and `Ũ` a set of angles such that for every `θ` in the
  period box with `Φ(θ) ≠ 0` exactly one `w` has `wθ ∈ Ũ`. If `1_Ũ Φ` is integrable on the box,
  then `Φ` is integrable on the box and `∫_box Φ = |W| ∫_box 1_Ũ Φ`.
  Proof: on the box, `Φ(θ) = ∑_w (1_Ũ Φ)(wθ)` (both sides vanish when `Φ(θ) = 0`; otherwise only
  the unique `w` contributes, and `Φ(wθ) = Φ(θ)`). Each summand is integrable on the box with the
  same integral as `1_Ũ Φ`, because the Weyl permutations preserve Lebesgue measure and the box
  (`MeasurePreserving.integrableOn_comp_preimage`, `MeasurePreserving.setIntegral_preimage_emb`).
