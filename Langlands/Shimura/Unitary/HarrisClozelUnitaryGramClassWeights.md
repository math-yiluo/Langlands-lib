# Gram-class weights of the unitary orbital integrals

## Overview

`G₀` is the rational unitary group of a division datum and `N₀` its group of norm-one adelic points. Fix a principal point `p` whose coordinates are a regular twisted norm `a`, and a measure `μC` on its centralizer `C(p)` in `N₀`. Consider an adelic point `x' ∈ N₀` whose coordinates are `x⁻¹ (1 ⊗ a) x` for a unit `x` of `𝔸_E ⊗_E A`. `HarrisClozelUnitaryAdelicOrbitalIntegrals` transports `μC` to the centralizer `C(x')`. When `μC` is right invariant, finite on compacts and positive on nonempty open sets, it shows that the orbital integral at `x'` with a compatible quotient measure is invariant under conjugation by `N₀`.

This module makes that orbital integral a function on adelic points and then on Gram classes:

- `unitaryAdelicOrbitalIntegral` is the orbital integral at `x'` for a chosen unit and a chosen compatible quotient measure. Let `μC` be right invariant, finite on compacts and positive on nonempty open sets, and let `x'` admit a compatible quotient measure. Then `unitaryAdelicOrbitalIntegral` at `x'` equals the orbital integral for every admissible choice, and it takes the same value at every conjugate of `x'` under `N₀`.
- The adelic Gram class `unitaryGramClass` (`HarrisClozelUnitaryGramClasses`) of `x` determines the conjugacy class of `x'` under `N₀`. `unitaryGramClassWeight` assigns to each quadratic idèle norm class `q` of `C / C₀` the value of `unitaryAdelicOrbitalIntegral` at a chosen point whose unit has Gram class `q`, and zero if no such point exists. Under the same hypotheses on `μC`, if `x'` admits a compatible quotient measure, the weight of the Gram class of `x` is the orbital integral at `x'`. The Gram class is only an injective invariant: not every norm class is the Gram class of a unit, and the weight is zero on the others.

A general section concerns a locally compact second countable subgroup with its Borel structure, with the ambient measure fixed. If a compatible quotient measure exists for one right Haar measure on the subgroup, then one exists for every right Haar measure on it. Here a right Haar measure is a right-invariant measure that is finite on compacts and positive on nonempty open sets.

## Setting

**Scaling.** `G` is a topological group with a measurable structure, `H ≤ G` a subgroup with a measurable multiplication, and `LeftQuotient H` the coset space `H \ G` with a measurable structure. `IsCompatible H μG μH ν` (`QuotientMeasure`) states that `ν` on `H \ G` is compatible with `μG` on `G` and the right-invariant `μH` on `H`.

**Adelic.** `D : CentralSimpleUnitaryData E F A n` is a CM datum with `A` a finite-dimensional central division algebra over `F`. `A` is also a `ℚ`-algebra compatibly with `E` and `F`, and the adèles `𝔸_E` of `E` carry a `ℚ`-algebra structure. `G₀ = D.rationalUnitaryGroupScheme` is assumed connected reductive (`hG₀`). `N₀ = normOneSubgroup ℚ G₀` carries Haar measure `Measure.haar`, `Γ₀ = rationalNormOneSubgroup ℚ G₀`, and `rationalNormOneEquiv D` gives the coordinates in `A` of the elements of `Γ₀`. `ι₀ = unitaryNormOneEquiv D _ hG₀` identifies `N₀` with the unitary group of `𝔸_E ⊗_E A` for the base-changed involution. `δ` is a unit of `A` such that `a = D.involution.twistedNorm δ` is regular over `F`, and `1 ⊗ a = baseChangeUnit (Adeles E) a`. For `q ∈ N₀`, `C(q) = twistedCentralizer (MonoidHom.id N₀) q` is its centralizer in `N₀`, and `g⁻¹ q g` is written `twistedConj (MonoidHom.id N₀) g q`. The coset spaces `C(q) \ N₀` carry their Borel structures.

`C = D.involution.normCentralizer δ` is the centralizer of `a` in `A` as an `E`-subalgebra, a field because `a` is regular, and `C₀ = regularNormFixedField σ δ` is the fixed field in `C` of the involution `x ↦ δ σ(x) δ⁻¹`, where `σ = D.toSecondKindInvolution`. When `a` is unitary, for instance when `a` is the coordinates of a point of `Γ₀` (hypothesis `hp` below), this involution agrees with `σ` on `C`. `C / C₀` is a quadratic extension of number fields, and `QuadraticIdeleNormClass C₀ C` is the quotient of the idèle group of `C₀` by the norms of idèles of `C`.

Throughout, `p ∈ Γ₀` has coordinates `a` (`hp`), `μC` is a right-invariant measure on `C(p)`, and `hx'` states `ι₀ x' = x⁻¹ (1 ⊗ a) x` for a unit `x` and `x' ∈ N₀`. `unitaryAdelicCentralizerMeasure D hG₀ δ x hp hx' μC` is the image of `μC` on `C(x')` (`HarrisClozelUnitaryAdelicOrbitalIntegrals`).

## Results

**Scaling.**

- `isCompatible_smul_subgroup h hc`: if `ν` is compatible with `μG` and `μH`, and `c ≠ 0` is a nonnegative real, then `c⁻¹ • ν` is compatible with `μG` and `c • μH`.
- `exists_isCompatible_of_isMulRightInvariant h`: let `H` be Borel, locally compact and second countable, and let `μH` and `μH'` be right-invariant measures on `H`, finite on compacts and positive on nonempty open sets. If some `ν` is compatible with `μG` and `μH`, then some `ν'` is compatible with `μG` and `μH'`.

**Adelic.**

- `twistedNorm_mem_unitary_of_rational D δ hp`: `a` is unitary.
- `conj_mem_unitary_of_unitaryNormOneEquiv D hG₀ δ x hx'`: `x⁻¹ (1 ⊗ a) x` is unitary for the base-changed involution.
- `unitaryAdelicOrbitalIntegral D hG₀ δ hp μC φ x'`, for `φ : N₀ → ℂ`: if some unit `x` satisfies `hx'` and some `ν` on `C(x') \ N₀` is compatible with Haar measure on `N₀` and `unitaryAdelicCentralizerMeasure` for `x`, it is `twistedOrbitalIntegral (MonoidHom.id N₀) x' ν φ` for a chosen such pair. Otherwise it is `0`.
- `unitaryAdelicOrbitalIntegral_eq D hG₀ δ hp μC φ x hx' ν hν`: let `μC` also be finite on compacts and positive on nonempty open sets. If `ν` is compatible with Haar measure and the transported measure for `x`, then `unitaryAdelicOrbitalIntegral` at `x'` is `twistedOrbitalIntegral (MonoidHom.id N₀) x' ν φ`. The measurable structure on `C(x') \ N₀` is a Borel instance argument.
- `unitaryAdelicOrbitalIntegral_twistedConj D hG₀ δ hp μC φ x hx' ν hν g`: under the same hypotheses, for every `g ∈ N₀`, `unitaryAdelicOrbitalIntegral` takes the same value at `g⁻¹ x' g` as at `x'`.
- `unitaryGramClassWeight D hG₀ δ hp μC φ q`, for `q : QuadraticIdeleNormClass C₀ C`: if some `x' ∈ N₀` and some unit `x` satisfy `hx'` with `unitaryGramClass σ δ _ x _ = q`, it is `unitaryAdelicOrbitalIntegral` at a chosen such `x'`. Otherwise it is `0`.
- `unitaryGramClassWeight_class D hG₀ δ hp μC φ x hx' ν hν`: under the hypotheses of `unitaryAdelicOrbitalIntegral_eq`, the weight of the Gram class `unitaryGramClass σ δ _ x _` is `unitaryAdelicOrbitalIntegral` at `x'`.

## Proofs

**Scaling.** The fibre average `quotientAverage` for `c • μH` is `c` times the one for `μH`. Integrating it against `c⁻¹ • ν` therefore gives the same value as integrating the average for `μH` against `ν`. Nonvanishing, regularity and right invariance pass to `c⁻¹ • ν`. For the existence statement, `exists_eq_smul_of_isMulRightInvariant` writes `μH'` as `c • μH` with `c ≠ 0` (uniqueness of right Haar measure), and `c⁻¹ • ν` is compatible.

**Orbital integrals.** In `unitaryAdelicOrbitalIntegral_eq`, the Borel structure on `C(x') \ N₀` is first replaced by `leftQuotientMeasurableSpace` through `BorelSpace.measurable_eq`. The chosen pair `(x₂, ν₂)` and the given pair `(x, ν)` are then compared by `twistedOrbitalIntegral_unitaryAdelicCentralizerMeasure_eq` with `g = 1`, which gives equal orbital integrals.

For invariance, `unitaryNormOneEquiv_twistedConj` shows that `x · ι₀ g` conjugates `1 ⊗ a` to the coordinates of `g⁻¹ x' g`. `unitaryAdelicCentralizerMeasure_mul` identifies the transported measure for `x · ι₀ g` with the image under `twistedCentralizerConj` of the one for `x`. Then `isCompatible_map_twistedConj` gives a compatible quotient measure at `g⁻¹ x' g`, namely the image of `ν`. Both values are rewritten by `unitaryAdelicOrbitalIntegral_eq`, and `twistedOrbitalIntegral_map_conj` equates them.

**Gram-class weights.** The weight of the Gram class `q` of `x` is `unitaryAdelicOrbitalIntegral` at the chosen point `x''`, with a unit `x₂` of the same Gram class. `unitaryGramClass_eq_iff` gives `u` in the adelic unitary group with `u⁻¹ (x₂⁻¹ (1 ⊗ a) x₂) u = x⁻¹ (1 ⊗ a) x`. With `g = ι₀⁻¹ u ∈ N₀`, applying `ι₀` shows `g⁻¹ x'' g = x'`, so `x''` is the conjugate of `x'` by `g⁻¹`. `unitaryAdelicOrbitalIntegral_twistedConj` at `x'` gives the value at `x'`.

## Origin

Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de GL(n)*, Publications mathématiques de l'IHÉS 73 (1991), §4.2, (4.3)–(4.5), printed pp. 121–122, writes the regular elliptic part of the trace formula of the unitary group as a sum over stable classes. In it, the orbital integrals at the points of a stable class are taken with centralizer measures that correspond under conjugation. This module packages those orbital integrals at the adelic conjugates of `p` as a function of the adelic Gram class, which labels the conjugacy classes under `N₀` inside the adelic stable class of `p`. The weights are the terms to be summed over Gram classes when the contributions of the rational classes in one stable class are regrouped. The module does not carry out this regrouping, and it does not compare these weights with the division algebra side.

The scaling statements are standard consequences of the uniqueness of Haar measure up to a positive scalar for quotient measures, as in Weil's integration formula on coset spaces.
