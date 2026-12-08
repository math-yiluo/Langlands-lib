# The orbital terms of the unitary trace formula by ambient classes

## Overview

`G₀` is the rational unitary group of a division datum, `N₀` its group of norm-one adelic points and `Γ₀ ≤ N₀` its principal subgroup. For a test function `f`, `r` is a family of representatives of the contributing conjugacy classes of `Γ₀`. Suppose that the coordinates in `A` of each representative `k` are the regular twisted norm of a unit `δ k`. Two representatives lie in the same ambient class when their coordinates are conjugate under `Aˣ`.

This module groups the representatives by ambient classes. If the fixed field of the centralizer of each coordinate has a real place and every representative carries an admissible triple of measures, the sum of the orbital terms over all representatives is a sum over the least index `k` of each ambient class. The term at `k` is the volume `vol((Γ₀ ∩ C(r_k)) \ C(r_k))` times the sum of the Gram-class weights over the contributing Gram classes of the ambient class of `δ k`.

## Setting

`D : CentralSimpleUnitaryData E F A n` is a CM datum with `A` a finite-dimensional central division algebra over `F`. `A` is also a `ℚ`-algebra compatibly with `E` and `F`, and the adèles `𝔸_E` of `E` carry a `ℚ`-algebra structure. `G₀ = D.rationalUnitaryGroupScheme` is assumed connected reductive (`hG₀`). `N₀ = normOneSubgroup ℚ G₀` carries Haar measure `Measure.haar`, `Γ₀ = rationalNormOneSubgroup ℚ G₀`, and `rationalNormOneEquiv D` gives the coordinates in `A` of the elements of `Γ₀`. For `q ∈ N₀`, `C(q) = twistedCentralizer (MonoidHom.id N₀) q` is its centralizer in `N₀`.

For a test function `f : N₀ → ℂ`, `r : ContributingTwistedClasses Γ₀ (MonoidHom.id N₀) f` is a family of pairwise non-conjugate representatives `r_j = r.representative j` (`j < r.count`) of the conjugacy classes under `Γ₀` of the points `γ ∈ Γ₀` such that `f` does not vanish identically on the conjugacy class of `γ` under `N₀`. `contributingUnitaryRepresentative D r j ∈ Aˣ` is the coordinate of `r_j` (`HarrisClozelUnitaryTraceGramClasses`). For a unit `δ` of `A`, `IsAmbientUnitaryConjugate σ δ g` states that `g ∈ Aˣ` is unitary and equal to `y⁻¹ (D.involution.twistedNorm δ) y` for some `y ∈ Aˣ` (`HarrisClozelUnitaryGramRegrouping`), where `σ = D.toSecondKindInvolution`.

For a unit `δ` with regular twisted norm, `C = D.involution.normCentralizer δ` is the centralizer field of the twisted norm and `C₀ = regularNormFixedField σ δ` is the fixed field in `C` of the involution `x ↦ δ σ(x) δ⁻¹`. When the twisted norm is unitary, this involution agrees with `σ` on `C`; in the summation theorem below the twisted norm of every `δ k` is unitary, being the coordinates of a point of `Γ₀`. The hypothesis `ha : D.involution.twistedNorm δ ∈ D.involution.unitary` is the unitarity of the twisted norm. `contributingGramClasses D hG₀ δ ha f` is the set of Gram classes in `QuadraticIdeleNormClass C₀ C` of the points `x⁻¹ (1 ⊗ D.involution.twistedNorm δ) x`, for `x ∈ (𝔸_E ⊗_E A)ˣ`, that are unitary and contributing for `f`, and `unitaryGramClassWeight D hG₀ δ hp μC φ q` is the weight of the Gram class `q`, the orbital integral of `φ` at an adelic point of that class with the centralizer measure transported from a measure `μC` on `C(p)`, where `p ∈ Γ₀` has coordinates `D.involution.twistedNorm δ` (`hp`) (`HarrisClozelUnitaryGramClassWeights`, `HarrisClozelUnitaryRationalGramWeights`).

`twistedOrbitalTerm Γ₀ (MonoidHom.id N₀) q ν νΓ' φ` is `vol_νΓ'((Γ₀ ∩ C(q)) \ C(q)) · O_q(φ)`, the orbital integral taken with `ν` on `C(q) \ N₀`. An admissible triple at `r_j` is a right-invariant measure `μ'' j` on `C(r_j)`, finite on compacts and positive on open sets, with `ν'' j` on `C(r_j) \ N₀` compatible with Haar measure on `N₀` and `μ'' j`, and `νΓ'' j` on `(Γ₀ ∩ C(r_j)) \ C(r_j)` compatible with `μ'' j` and counting measure. The measurable structures on these coset spaces are Borel instance arguments.

## Results

- `ambientRepresentativeIndices D r δ`: the finite set of indices `j` such that the coordinates of `r_j` are an ambient unitary conjugate of `D.involution.twistedNorm δ`.
- `mem_ambientRepresentativeIndices_iff D r δ j`: membership in `ambientRepresentativeIndices D r δ` is `IsAmbientUnitaryConjugate σ δ (contributingUnitaryRepresentative D r j)`.
- `ambientRepresentativeIndices_partition D r δ hδ`: let `δ : Fin r.count → Aˣ` satisfy `contributingUnitaryRepresentative D r k = D.involution.twistedNorm (δ k)` for every `k` (`hδ`). Then every `k` lies in `ambientRepresentativeIndices D r (δ k)`, and if `j` lies in `ambientRepresentativeIndices D r (δ k)`, the sets for `δ j` and `δ k` are equal.
- `sum_twistedOrbitalTerm_eq_sum_leastIndices D hG₀ r δ hδ hw μ'' ν'' νΓ'' hν'' hνΓ'' φ`: let `δ : Fin r.count → Aˣ` be such that the coordinates of each `r_k` are `D.involution.twistedNorm (δ k)` (`hδ`), with each `D.involution.twistedNorm (δ k)` regular over `F` (instance arguments `Fact (IsRegular ..)`). Suppose that each fixed field `regularNormFixedField σ (δ k)` has a real place (`hw`) and that every representative carries an admissible triple `(μ'' j, ν'' j, νΓ'' j)`. Then for every `φ : N₀ → ℂ`,

  `∑_j twistedOrbitalTerm Γ₀ (MonoidHom.id N₀) r_j (ν'' j) (νΓ'' j) φ = ∑_k vol_{νΓ'' k}((Γ₀ ∩ C(r_k)) \ C(r_k)) · ∑ᶠ q ∈ contributingGramClasses D hG₀ (δ k) _ f, unitaryGramClassWeight D hG₀ (δ k) (hδ k) (μ'' k) φ q`,

  where `k` runs over the indices with `k ∈ I_k` and `k ≤ j` for all `j ∈ I_k`, with `I_k = ambientRepresentativeIndices D r (δ k)`, that is, over the least index of each ambient class. The volume is `(νΓ'' k Set.univ).toReal`.

## Proofs

**Partition.** The coordinates of `r_k` are `D.involution.twistedNorm (δ k)`, which is unitary (`contributingUnitaryRepresentative_mem_unitary`) and conjugate to itself by `1`, so `k ∈ I_k`. If `j ∈ I_k`, the twisted norms of `δ j` and `δ k` are conjugate by some `y ∈ Aˣ`. Composing conjugations by `y` or `y⁻¹` shows that the ambient classes of `δ j` and `δ k` contain the same coordinates, so `I_j = I_k`.

**Sum.** `sum_eq_sum_leastIndices` (`HarrisClozelFibreTraceExpansion`) rewrites a sum over all indices, for a family of sets with the two properties of the partition, as a sum over least indices `k` of sums over `I_k`. For each least index `k`, `Finset.sum_subtype` with `mem_ambientRepresentativeIndices_iff` turns the sum over `I_k` into the sum over the subtype of representatives in the ambient class of `δ k`. `sum_twistedOrbitalTerm_contributingRepresentative_eq` (`HarrisClozelUnitaryRationalGramWeights`), applied with `p = r_k`, `μC = μ'' k`, `νΓ = νΓ'' k` and a real place of `regularNormFixedField σ (δ k)`, evaluates that sum.

## Origin

Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de GL(n)*, Publications mathématiques de l'IHÉS 73 (1991), §4.2, (4.3)–(4.5), printed pp. 121–122, regroups the regular elliptic terms of the trace formula of the unitary group by stable classes. This module carries out that regrouping for all principal contributing classes whose coordinates are regular twisted norms, using the conjugacy classes of the coordinates under `Aˣ` as the ambient classes. Each ambient class contributes one volume times a sum of weights indexed by adelic Gram classes. The module does not compare these weights or volumes with the division algebra side of the trace formula.
