# Orbital integrals at adelic conjugates in the unitary group

## Overview

`G₀` is the rational unitary group of a division datum, `N₀` its group of norm-one adelic points and `Γ₀ ≤ N₀` its principal subgroup. Fix a point `p ∈ Γ₀` whose coordinates are a regular twisted norm `a`, and a measure `μC` on its centralizer `C(p)` in `N₀`. For each adelic point `x'` whose coordinates are `x⁻¹ (1 ⊗ a) x` for a unit `x` of `𝔸_E ⊗_E A`, the isomorphism `unitaryCentralizerAdelicConj` (`HarrisClozelUnitaryAdelicCentralizerConj`) carries `μC` to a measure on `C(x')`. This module shows:

- this transported measure does not depend on `x`;
- at a principal point `p'` whose coordinates are `y⁻¹ a y` with `y ∈ Aˣ`, it is the image of `μC` under `unitaryCentralizerConj` (`HarrisClozelUnitaryCentralizerTransport`), the measure used in `HarrisClozelUnitaryCentralizerVolumes`;
- the orbital integral at `x'` taken with a quotient measure compatible with Haar measure on `N₀` and the transported measure depends only on the conjugacy class of `x'` under `N₀`.

## Setting

`D : CentralSimpleUnitaryData E F A n` is a CM datum with `A` a finite-dimensional central division algebra over `F`. `A` is also a `ℚ`-algebra compatibly with `E` and `F`, and the adèles `𝔸_E` of `E` carry a `ℚ`-algebra structure. `G₀ = D.rationalUnitaryGroupScheme` is assumed connected reductive (`hG₀`). `N₀ = normOneSubgroup ℚ G₀` carries Haar measure `Measure.haar`, `Γ₀ = rationalNormOneSubgroup ℚ G₀`, and `rationalNormOneEquiv D` gives the coordinates in `A` of the elements of `Γ₀`. `ι₀ = unitaryNormOneEquiv D _ hG₀` identifies `N₀` with the unitary group of `𝔸_E ⊗_E A` for the base-changed involution. `δ` is a unit of `A` such that `a = D.involution.twistedNorm δ` is regular over `F`, and `1 ⊗ a = baseChangeUnit (Adeles E) a`. For `q ∈ N₀`, `C(q) = twistedCentralizer (MonoidHom.id N₀) q` is its centralizer in `N₀`, and `g⁻¹ q g` is written `twistedConj (MonoidHom.id N₀) g q`.

Throughout, `p ∈ Γ₀` has coordinates `a` (`hp`), and `hx'` states `ι₀ x' = x⁻¹ (1 ⊗ a) x` for a unit `x` and `x' ∈ N₀`.

## Results

- `unitaryAdelicCentralizerMeasure D hG₀ δ x hp hx' μC : Measure C(x')` is the image of `μC` under `unitaryCentralizerAdelicConj D hG₀ δ x hp hx'`.
- Instances: the transported measure is right invariant if `μC` is, finite on compacts if `μC` is, and positive on open sets if `μC` is.
- `unitaryAdelicCentralizerMeasure_eq x₁ x₂ hp hx₁ hx₂ μC`: if `x₁` and `x₂` both conjugate `1 ⊗ a` to the coordinates of `x'`, the two transported measures are equal.
- `unitaryAdelicCentralizerMeasure_rational y hp hp' μC`: if `p' ∈ Γ₀` has coordinates `y⁻¹ a y` with `y ∈ Aˣ`, the transported measure for `x = 1 ⊗ y` is `Measure.map (unitaryCentralizerConj D hG₀ δ y hp hp') μC`. The condition `hx'` for `1 ⊗ y` is `unitaryNormOneEquiv_of_rational_conj`.
- `unitaryAdelicCentralizerMeasure_mul x hp hx' g μC`: for `g ∈ N₀`, the transported measure for `x · ι₀ g` on `C(g⁻¹ x' g)` is the image of the transported measure for `x` under the conjugation `twistedCentralizerConj (MonoidHom.id N₀) x' g` (`BaseChange/TwistedOrbitalConjugation`).
- `twistedOrbitalIntegral_unitaryAdelicCentralizerMeasure_eq`: let `x₁', x₂' ∈ N₀` satisfy `ι₀ x₁' = x₁⁻¹ (1 ⊗ a) x₁` and `ι₀ x₂' = x₂⁻¹ (1 ⊗ a) x₂`, and let `x₂' = g⁻¹ x₁' g` for some `g ∈ N₀`. Let `μC` be right invariant, finite on compacts and positive on open sets. For `i = 1, 2`, let `νᵢ` on `C(xᵢ') \ N₀` be compatible with Haar measure on `N₀` and the transported measure for `xᵢ`; the measurable structures on these coset spaces are Borel instance arguments. Then for every `φ : N₀ → ℂ`, the orbit function of `φ` at `x₂'` is `ν₂`-integrable if and only if the one at `x₁'` is `ν₁`-integrable, and `twistedOrbitalIntegral (MonoidHom.id N₀) x₂' ν₂ φ = twistedOrbitalIntegral (MonoidHom.id N₀) x₁' ν₁ φ`.

## Proofs

The instances follow from `isMulRightInvariant_map` (`QuotientMeasureEquiv`), `IsFiniteMeasureOnCompacts.map` and `Continuous.isOpenPosMeasure_map`, since `unitaryCentralizerAdelicConj` is an isomorphism of topological groups.

The three equalities of measures are images under equal maps. `unitaryCentralizerAdelicConj_apply_eq`, `unitaryCentralizerConj_eq_unitaryCentralizerAdelicConj` and `unitaryCentralizerAdelicConj_mul` (`HarrisClozelUnitaryAdelicCentralizerConj`) identify the maps, and `Measure.map_map` composes the images.

**Invariance of the orbital integral.** Replace `x₂'` by `g⁻¹ x₁' g` and the Borel structures on the coset spaces by `leftQuotientMeasurableSpace`, which is `borel`. Both `x₂` and `x₁ · ι₀ g` conjugate `1 ⊗ a` to the coordinates of `x₂'` (`unitaryNormOneEquiv_twistedConj`). By independence of the unit and `unitaryAdelicCentralizerMeasure_mul`, the transported measure for `x₂` is the image under `twistedCentralizerConj` of the one for `x₁`. `isCompatible_map_twistedConj` then shows that the image of `ν₁` under left translation `twistedOrbitQuotientConj` is compatible with Haar measure and the transported measure for `x₂`. The centralizer `C(x₂')` is closed (`isClosed_twistedCentralizer`), so `IsCompatible.unique` (`QuotientCompatibleScaling`) shows that `ν₂` is this image. `twistedOrbitalIntegral_map_conj` gives the integrability and the equality of orbital integrals.

## Origin

Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de GL(n)*, Publications mathématiques de l'IHÉS 73 (1991), §4.2, (4.3)–(4.5), printed pp. 121–122, writes the regular elliptic part of the trace formula of the unitary group as a sum over stable classes. In it, the orbital integrals at the points of a stable class are taken with centralizer measures that correspond under conjugation. This module constructs these measures at the adelic points conjugate to `p` under the units of `𝔸_E ⊗_E A`. It shows that the resulting orbital integrals depend only on the conjugacy class under `N₀`, and that at the principal points they use the measures of `HarrisClozelUnitaryCentralizerVolumes`. It does not compare orbital integrals in different conjugacy classes under `N₀` or with the division algebra side.
