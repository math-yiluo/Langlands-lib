# Volumes of unitary centralizers along conjugation

## Overview

The geometric side of the simple trace formula of the rational unitary group `G₀` is a sum of orbital terms `vol((Γ₀ ∩ C(p)) \ C(p)) · O_p(φ)`, one for each contributing conjugacy class of the principal subgroup `Γ₀`, where `C(p)` is the centralizer of a representative `p`. This module compares the terms of two principal points `p` and `p'` whose coordinates in `A` are a regular twisted norm `a` and a conjugate `y⁻¹ a y` by a unit `y` of `A`. The unit `y` need not be unitary.

`unitaryCentralizerConj` (`HarrisClozelUnitaryCentralizerTransport`) is an isomorphism of topological groups `C(p) ≅ C(p')` that matches the principal points. So the image of a measure on `C(p)` gives `(Γ₀ ∩ C(p')) \ C(p')` the same volume as `(Γ₀ ∩ C(p)) \ C(p)`. Hence the orbital term at `p'` is the volume at `p` times an orbital integral at `p'`, taken with the transported measure.

## A general transport of volumes

`C` and `C'` are topological groups with their Borel σ-algebras, `e : C ≃ₜ* C'` an isomorphism of topological groups, and `Λ ≤ C`, `Λ' ≤ C'` subgroups with `e x ∈ Λ' ↔ x ∈ Λ` for all `x` (`h`). `LeftQuotient Λ` is the coset space `Λ \ C`.

- `leftQuotientCongr e Λ Λ' h : LeftQuotient Λ ≃ₜ LeftQuotient Λ'` is the induced homeomorphism `Λ x ↦ Λ' e(x)`, with `leftQuotientCongr_mk`.
- `exists_isCompatible_count_map e Λ Λ' h μC νq hν`: let `νq` on `Λ \ C` be compatible with a measure `μC` on `C` and counting measure on `Λ` (`IsCompatible Λ μC Measure.count νq`). Then some measure `ν'` on `Λ' \ C'` is compatible with the image `e_* μC` and counting measure on `Λ'`, and `ν'(Λ' \ C') = νq(Λ \ C)`.

**Proof.** Take `ν'` to be the image of `νq` under `leftQuotientCongr`. `isCompatible_map_equiv` (`QuotientMeasureEquiv`) carries the compatibility along the three images under `e`, its restriction `Λ ≅ Λ'` (`subgroupContinuousMulEquiv`) and the quotient map. The restriction carries counting measure to counting measure (`map_count_measurableEquiv`), and the image of a measure has the same total mass.

## The unitary group of a division datum

`D : CentralSimpleUnitaryData E F A n` is a CM datum with `A` a finite-dimensional central division algebra over `F`. `A` is also a `ℚ`-algebra compatibly with `E` and `F`, and the adèles `𝔸_E` of `E` carry a `ℚ`-algebra structure. `G₀ = D.rationalUnitaryGroupScheme` is assumed connected reductive (`hG₀`). `N₀ = normOneSubgroup ℚ G₀` is its norm-one subgroup of adelic points, with Haar measure `Measure.haar`. `Γ₀ = rationalNormOneSubgroup ℚ G₀` is the principal subgroup, and `rationalNormOneEquiv D` gives the coordinates in `A` of its elements. `δ` is a unit of `A` such that `a = D.involution.twistedNorm δ` is regular over `F`.

Let `y` be a unit of `A`, and let `p, p' ∈ Γ₀` have coordinates `a` (`hp`) and `y⁻¹ a y` (`hp'`). Write `C(p)` for `twistedCentralizer (MonoidHom.id N₀) p`, the centralizer of `p` in `N₀`, and `Φ = unitaryCentralizerConj D hG₀ δ y hp hp' : C(p) ≅ C(p')`. The measurable structures on the coset spaces are instance arguments with `BorelSpace`, as in `SimpleTraceGeometricExpansion`.

- `exists_isCompatible_unitaryCentralizerConj D hG₀ δ y hp hp' μC νΓ hνΓ`: let `νΓ` on `(Γ₀ ∩ C(p)) \ C(p)` be compatible with a measure `μC` on `C(p)` and counting measure. Then some measure on `(Γ₀ ∩ C(p')) \ C(p')` is compatible with `Φ_* μC` and counting measure, and has the same total mass as `νΓ`. This is `exists_isCompatible_count_map` for `Φ` with `Λ = Γ₀ ∩ C(p)` and `Λ' = Γ₀ ∩ C(p')`. The condition `h` is `mem_rational_unitaryCentralizerConj_iff`.
- `twistedOrbitalTerm_eq_of_unitaryCentralizerConj`: let `μC` on `C(p)` be finite on compacts and positive on open sets, and `νΓ` as before. Let `μC' = Φ_* μC` (`hμ`), with its right invariance as an instance argument, and let `νC'` on `C(p') \ N₀` be compatible with Haar measure and `μC'`. Let `(μ'', ν'', νΓ'')` be any admissible triple at `p'`, in the sense of `TwistedOrbitalTermInvariance`. Then:
  - `νΓ''` has finite total mass if and only if `νΓ` does;
  - for every `φ : N₀ → ℂ`, the orbit function of `φ` at `p'` is integrable for `ν''` if and only if it is for `νC'`;
  - for every `φ`, `twistedOrbitalTerm Γ₀ (MonoidHom.id N₀) p' ν'' νΓ'' φ = νΓ((Γ₀ ∩ C(p)) \ C(p)) · twistedOrbitalIntegral (MonoidHom.id N₀) p' νC' φ`.

  The right invariance of `μC'` is an instance argument. It holds when `μC` is right invariant, by `isMulRightInvariant_map` (`QuotientMeasureEquiv`); the statement itself does not use right invariance of `μC`.

**Proof.** The image `Φ_* μC` is finite on compacts and positive on open sets, since `Φ` is a homeomorphism. By the first statement, it belongs to an admissible triple `(Φ_* μC, νC', νΓ')` at `p'` with `νΓ'` of the same total mass as `νΓ`. `twistedOrbitalTerm_eq_of_isCompatible` compares this triple with `(μ'', ν'', νΓ'')`: the volumes are finite together, the orbit functions are integrable together, and the orbital terms agree.

## Origin

Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de GL(n)*, Publications mathématiques de l'IHÉS 73 (1991), §4.2, (4.3)–(4.5), printed pp. 121–122, regroups the regular elliptic terms of the trace formula of the unitary group into stable classes. The rational classes of one stable class have isomorphic centralizers, and their volumes are taken with corresponding measures. The module proves this for the classes in one conjugacy class of `Aˣ` that contains a regular twisted norm. It does not formalize the identification of stable conjugacy with conjugacy under `Aˣ`. It does not compare the orbital integrals at different points of a class.
