# Conjugation of unitary centralizers by adelic units

## Overview

`G₀` is the rational unitary group of a division datum, `N₀` its group of norm-one adelic points and `Γ₀ ≤ N₀` its principal subgroup. Let `p ∈ Γ₀` be a point whose coordinates in `A` are a regular twisted norm `a`. The adelic points of `N₀` conjugate to `p` under the units of `𝔸_E ⊗_E A` are the points `x'` whose coordinates are `x⁻¹ (1 ⊗ a) x` for a unit `x`. This module constructs the isomorphism of centralizers `C(p) ≅ C(x')` given by conjugation by `x` and proves three properties:

- it depends only on `x'`, not on the choice of `x`;
- for `x = 1 ⊗ y` with `y ∈ Aˣ` and `x'` a principal point, it is `unitaryCentralizerConj` (`HarrisClozelUnitaryCentralizerTransport`);
- replacing `x` by `x g` with `g ∈ N₀` composes it with the conjugation `twistedCentralizerConj` (`BaseChange/TwistedOrbitalConjugation`) by `g`, onto the centralizer of `g⁻¹ x' g`.

## Setting

`D : CentralSimpleUnitaryData E F A n` is a CM datum with `A` a finite-dimensional central division algebra over `F`. `A` is also a `ℚ`-algebra compatibly with `E` and `F`, and the adèles `𝔸_E` of `E` carry a `ℚ`-algebra structure. `G₀ = D.rationalUnitaryGroupScheme` is assumed connected reductive (`hG₀`). `N₀ = normOneSubgroup ℚ G₀`, `Γ₀ = rationalNormOneSubgroup ℚ G₀`, and `rationalNormOneEquiv D` gives the coordinates in `A` of the elements of `Γ₀`. `ι₀ = unitaryNormOneEquiv D _ hG₀` identifies `N₀` with the unitary group of `𝔸_E ⊗_E A` for the base-changed involution (`HarrisClozelUnitaryTraceClasses`). `δ` is a unit of `A` such that `a = D.involution.twistedNorm δ` is regular over `F`, and `1 ⊗ a = baseChangeUnit (Adeles E) a`. For a point `q` of `N₀`, `C(q) = twistedCentralizer (MonoidHom.id N₀) q` is its centralizer in `N₀`.

Throughout, `p ∈ Γ₀` has coordinates `a` (`hp`), `x` is a unit of `𝔸_E ⊗_E A`, and `x' ∈ N₀` has `ι₀ x' = x⁻¹ (1 ⊗ a) x` (`hx'`).

## Results

- `unitaryCentralizerAdelicConj D hG₀ δ x hp hx' : C(p) ≃ₜ* C(x')` is an isomorphism of topological groups.
- `unitaryNormOneEquiv_unitaryCentralizerAdelicConj`: for `t ∈ C(p)`, `ι₀ (Φ t) = x⁻¹ (ι₀ t) x`, where `Φ = unitaryCentralizerAdelicConj D hG₀ δ x hp hx'`.
- `unitaryCentralizerAdelicConj_apply_eq x₁ x₂ hp hx₁ hx₂ t`: if both `x₁` and `x₂` conjugate `1 ⊗ a` to the coordinates of the same `x'`, then the two isomorphisms agree at every `t ∈ C(p)`.
- `unitaryNormOneEquiv_of_rational_conj D hG₀ δ y hp'`: if `p' ∈ Γ₀` has coordinates `y⁻¹ a y` with `y ∈ Aˣ`, then `ι₀ p' = (1 ⊗ y)⁻¹ (1 ⊗ a) (1 ⊗ y)`.
- `unitaryNormOneEquiv_unitaryCentralizerConj`: for `t ∈ C(p)`, `ι₀ (unitaryCentralizerConj D hG₀ δ y hp hp' t) = (1 ⊗ y)⁻¹ (ι₀ t) (1 ⊗ y)`.
- `unitaryCentralizerConj_eq_unitaryCentralizerAdelicConj`: `unitaryCentralizerConj D hG₀ δ y hp hp'` and `unitaryCentralizerAdelicConj` for `x = 1 ⊗ y` agree at every `t ∈ C(p)`.
- `unitaryNormOneEquiv_twistedConj D hG₀ δ x hx' g`: for `g ∈ N₀`, `ι₀ (g⁻¹ x' g) = (x ι₀ g)⁻¹ (1 ⊗ a) (x ι₀ g)`. Here `g⁻¹ x' g` is written `twistedConj (MonoidHom.id N₀) g x'`.
- `unitaryCentralizerAdelicConj_mul D hG₀ δ x hp hx' g t`: the isomorphism for `x ι₀ g` sends `t` to `twistedCentralizerConj (MonoidHom.id N₀) x' g (Φ t) = g⁻¹ (Φ t) g`.

## Proofs

**The isomorphism.** In the coordinates `U₀` of `N₀` in `𝔸_ℚ ⊗_ℚ A`, which are identified with `𝔸_E ⊗_E A` by `rationalTensorAdelesEquiv E A`, the point `x'` is the conjugate of `p` by the unit corresponding to `x`. An element of `U₀` that commutes with `1 ⊗ a` stays unitary under conjugation by `x`, and an element commuting with `x⁻¹ (1 ⊗ a) x` stays unitary under conjugation by `x⁻¹`, by `conj_mem_unitary_of_commute` and `conj_inv_mem_unitary_of_commute` (`HarrisClozelUnitaryCentralizerTransport`). So `subgroupCentralizerConj` gives an isomorphism of the two centralizers in `U₀`, and `unitaryCentralizerAdelicConj` is its transport to `N₀` along `twistedCentralizerEquiv`. Its coordinate formula follows from the formulas for these three maps.

**Independence of `x`.** Let `T = ι₀ t` and `d = x₂ x₁⁻¹`. Since `x₁⁻¹ (1 ⊗ a) x₁ = x₂⁻¹ (1 ⊗ a) x₂`, `d` commutes with `1 ⊗ a`. So does `T`, because `t` commutes with `p`. Since `a` is regular, two elements of `𝔸_E ⊗_E A` that commute with `1 ⊗ a` commute with each other (`commute_of_commute_baseChangeUnit`). Hence `x₁⁻¹ T x₁ = x₂⁻¹ (d T) x₁ = x₂⁻¹ (T d) x₁ = x₂⁻¹ T x₂`, and `ι₀` is injective.

**Comparison with `unitaryCentralizerConj`.** `unitaryCentralizerConj` has the same three-step form, with the conjugating unit `1 ⊗ y` of `𝔸_ℚ ⊗_ℚ A`, which corresponds to `1 ⊗ y` in `𝔸_E ⊗_E A`. The coordinate formula for the composite of the three maps therefore gives `ι₀ (Φ_y t) = (1 ⊗ y)⁻¹ (ι₀ t) (1 ⊗ y)`, the same value as for `unitaryCentralizerAdelicConj` with `x = 1 ⊗ y`. The formula for `ι₀ p'` follows from `unitaryNormOneEquiv_rational` (`HarrisClozelUnitaryTraceClasses`).

**Conjugation by `N₀`.** Both sides have coordinates `(x ι₀ g)⁻¹ (ι₀ t) (x ι₀ g)`, by the coordinate formula and `twistedCentralizerConj_apply_coe`.

## Origin

Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de GL(n)*, Publications mathématiques de l'IHÉS 73 (1991), §4.2, (4.3)–(4.5), printed pp. 121–122, writes the regular elliptic part of the trace formula of the unitary group as a sum over stable classes. Within a stable class it compares the orbital integrals at the adelic points of the class using centralizer measures that correspond under conjugation. This module supplies the isomorphisms of centralizers along adelic conjugation used for that comparison: they are canonical, they extend the rational isomorphisms `unitaryCentralizerConj`, and they are compatible with conjugation by `N₀`. It does not construct measures or compare orbital integrals.
