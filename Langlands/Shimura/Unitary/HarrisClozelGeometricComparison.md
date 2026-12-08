# The geometric comparison between the division group and the unitary group

## Overview

Clozel (1991, §4, proof of Lemma 4.6) compares the geometric side `t_d` of the twisted trace formula on the Harris division group with the geometric side `t_u` of the trace formula on the unitary group `G₀`, and finds `t_d = t_u / 2`. In the Library both sides are already grouped by the conjugacy class in `Aˣ` of a twisted norm:

- On the division side, `t_d` is a sum over the least indices of the twisted norm fibres, `divisionFibreRepresentatives D δ r`, of the volume of `(Γ ∩ C_k) \ C_k` times half the sum of the class weights of the fibre (`exists_canonicalSimpleTraceGeometricExpansion_eq_sum_fibre_half_of_regularSupport`).
- On the unitary side, the sum of the orbital terms is a sum over the least indices of the ambient classes of the volume of `(Γ₀ ∩ C(r_k)) \ C(r_k)` times the sum of the Gram-class weights over the contributing Gram classes (`sum_twistedOrbitalTerm_eq_sum_leastIndices`).

This module names the two total weights and proves `t_d = t_u / 2` from three conditions on them: at matched indices the total weights agree, and at unmatched indices they vanish. These conditions are hypotheses of the theorem; they are not proved here. The volumes are matched by transporting measures through the isomorphism of centralizers `divisionUnitaryCentralizerEquiv`.

## Setting

`E` is a totally real number field, `F` a totally complex quadratic extension of `E`, and `A` a finite-dimensional central `F`-algebra that is a division ring, with compatible `E`-algebra and `ℚ`-algebra structures. `D : CentralSimpleUnitaryData E F A n` is the unitary datum, and `hG₀` states that its unitary group scheme `G₀` is connected reductive. The involution `D.involution` has twisted norm `N(δ) = δ σ(δ)⁻¹` (`twistedNorm`). `IsConj` is Mathlib's conjugacy relation in the group `Aˣ`.

On the division side, `Gd` is the Harris division group over `F` and `hG` states that it is connected reductive. `Nd` is the group of its norm-one adelic points and `Γ` the subgroup of principal norm-one points. `coord` (`divisionAdelicTensorUnitsEquiv`) identifies the adelic points of `Gd` with `(𝔸_E ⊗_E A)ˣ`, `s` is the extension of the involution to `𝔸_E ⊗_E A`, and `baseChangeUnit (Adeles E) y` is `1 ⊗ y`. For a unit `δ` with regular twisted norm, `divisionNormOneFibreCentralizer D δ` is the centralizer `C_δ` of the twisted norm fibre of `δ` in `Nd`. `divisionNormOneFibreClassWeight D δ ν φ q` is the fibre orbital integral of `φ`, taken with the quotient measure `ν` on `C_δ \ Nd`, at a fibre point whose quadratic idèle norm class is `q`, and `0` if no fibre point has class `q`.

On the unitary side, `N₀` is the group of norm-one adelic points of `G₀` and `Γ₀` the subgroup of principal norm-one points. `rationalNormOneEquiv D` identifies `Γ₀` with `D.involution.unitary`. For `p ∈ Γ₀`, `C(p)` is the centralizer `twistedCentralizer (MonoidHom.id N₀) p`. If the coordinates of `p` are `N(δ)`, then `divisionUnitaryCentralizerEquiv D hG₀ δ hG p hp : C_δ ≃ₜ* C(p)` is the isomorphism of topological groups of module `HarrisClozelDivisionUnitaryCentralizers`. `contributingGramClasses D hG₀ δ ha f` is the set of Gram classes of the units `x` of `𝔸_E ⊗_E A` for which `x⁻¹ (1 ⊗ N(δ)) x` is unitary and contributes for `f` (module `HarrisClozelUnitaryRationalGramWeights`). `unitaryGramClassWeight D hG₀ δ hp μC f q` is the adelic orbital integral of `f`, with centralizer measure `μC`, at a point of Gram class `q`, and `0` if no point has class `q` (module `HarrisClozelUnitaryGramClassWeights`).

`SimpleTraceGeometricExpansion Γ₀ (MonoidHom.id N₀) μ f t r` states that, for every admissible choice of measures on the centralizers `C(r_j)` of the representatives and on their quotients, `t` is the sum over `j` of `vol((Γ₀ ∩ C(r_j)) \ C(r_j))` times the orbital integral of `f` at `r_j`. `unitaryAmbientRepresentatives D r δ` is the set of least ambient indices of module `HarrisClozelNormClassMatching`.

## Definitions

- `divisionFibreTotalWeight D δ ν φ`: the sum `∑ᶠ q, divisionNormOneFibreClassWeight D δ ν φ q` of the class weights over all quadratic idèle norm classes `q`. This is the fibre weight that the division side of the trace formula carries, before the factor `1/2`.
- `unitaryContributingTotalWeight D hG₀ δ hp μC f`: for `p ∈ Γ₀` with coordinates `N(δ)` (`hp`) and a right-invariant measure `μC` on `C(p)`, the sum `∑ᶠ q ∈ contributingGramClasses D hG₀ δ _ f, unitaryGramClassWeight D hG₀ δ hp μC f q`. This is the weight that the unitary side carries at the least index of an ambient class.

## Results

`geometricSide_eq_half_of_matching`. Let `μF δ` be right-invariant measures on the centralizers `C_δ`, finite on compacts and positive on open sets, one for each unit `δ`. Let `νF δ` be measures on `C_δ \ Nd`, and let `νΓF δ` on `(Γ ∩ C_δ) \ C_δ` be compatible (`IsCompatible`) with `μF δ` and counting measure.

Division data: units `δd k` with regular twisted norms and points `rd k ∈ Γ` for `k : Fin m`, with `s.twistedNorm (coord (rd k)) = s.twistedNorm (1 ⊗ δd k)` (`hδd`). A function `φd` on `Nd`, and

`t_d = ∑ k ∈ divisionFibreRepresentatives D δd rd, vol_{νΓF (δd k)}((Γ ∩ C_{δd k}) \ C_{δd k}) · (divisionFibreTotalWeight D (δd k) (νF (δd k)) φd / 2)` (`htd`).

Unitary data: a function `f` on `N₀`, a family `r` of contributing twisted classes of `f` for the identity involution with representatives `r_j ∈ Γ₀`, and `t_u` with `SimpleTraceGeometricExpansion Γ₀ (MonoidHom.id N₀) haar f t_u r_j` (`hexp`). Units `δu j` with regular twisted norms such that the coordinates of `r_j` are `N(δu j)` (`hδu`), and such that the fixed field `regularNormFixedField σ (δu j)` of the centralizer of `N(δu j)` has a real place (`hw`). Write `Φ_j = divisionUnitaryCentralizerEquiv D hG₀ (δu j) hG r_j (hδu j)`. For each `j` some measure on `C(r_j) \ N₀` is compatible with Haar measure on `N₀` and the image measure `Φ_j(μF (δu j))` (`hνC`).

Matching hypotheses, with `T` the set of twisted norms `N(δu k')` for `k' ∈ unitaryAmbientRepresentatives D r δu`:

- (`hT`) for each `k`, either `N(δd k) ∈ T` or no conjugate `y⁻¹ N(δd k) y` by a unit `y` of `A` lies in `T`;
- (`hmatch`) if `k ∈ divisionFibreRepresentatives D δd rd`, `k' ∈ unitaryAmbientRepresentatives D r δu` and `N(δd k) = N(δu k')`, then `δu k' = δd k`;
- (`hassoc`) for each `k' ∈ unitaryAmbientRepresentatives D r δu`, `divisionFibreTotalWeight D (δu k') (νF (δu k')) φd = unitaryContributingTotalWeight D hG₀ (δu k') (hδu k') (Φ_{k'}(μF (δu k'))) f`;
- (`hd0`) `divisionFibreTotalWeight D (δd k) (νF (δd k)) φd = 0` for each `k ∈ divisionFibreRepresentatives D δd rd` such that `N(δd k)` is conjugate to `N(δu k')` for no `k' ∈ unitaryAmbientRepresentatives D r δu`;
- (`hu0`) `unitaryContributingTotalWeight D hG₀ (δu k') (hδu k') (Φ_{k'}(μF (δu k'))) f = 0` for each `k' ∈ unitaryAmbientRepresentatives D r δu` such that `N(δu k')` is conjugate to `N(δd k)` for no `k ∈ divisionFibreRepresentatives D δd rd`.

Then `t_d = t_u / 2`.

The dichotomy `hT` is the conclusion of `exists_simpleTraceGeometricExpansion_norm_mem` (module `HarrisClozelUnitaryNormRepresentatives`) for this set `T`, after a change of the division representatives. The hypothesis `hassoc` is the comparison of the local stable weights, and `hd0`, `hu0` are the vanishing of the weights of classes that do not transfer. None of these three is proved in this module.

## Proofs

The private instance `instIsMulRightInvariantMapCentralizer` states that `Φ_j(ρ)` is right-invariant when `ρ` is (`isMulRightInvariant_map`). The proof of `geometricSide_eq_half_of_matching` sets `μ'' j = Φ_j(μF (δu j))`, a right-invariant measure on `C(r_j)` that is finite on compacts (`Measure.IsFiniteMeasureOnCompacts.map`) and positive on open sets (`Continuous.isOpenPosMeasure_map`). It chooses quotient measures `ν'' j` from `hνC`, and from `exists_isCompatible_divisionUnitaryCentralizer` measures `νΓ'' j` on `(Γ₀ ∩ C(r_j)) \ C(r_j)` compatible with `μ'' j` and counting measure, with total mass `νΓF (δu j) univ`.

With these measures `hexp` writes `t_u` as the sum of the orbital terms, and `sum_twistedOrbitalTerm_eq_sum_leastIndices` regroups it as

`t_u = ∑ k' ∈ unitaryAmbientRepresentatives D r δu, vol_{νΓ'' k'} · unitaryContributingTotalWeight D hG₀ (δu k') (hδu k') (μ'' k') f`.

Dividing by `2` termwise (`Finset.sum_div`), the claim becomes an equality of a sum over the least fibre indices and a sum over the least ambient indices. `sum_divisionFibreRepresentatives_eq_sum_unitaryAmbientRepresentatives` reduces it to three conditions on the terms:

- At matched indices `k`, `k'` with `N(δd k) = N(δu k')`, `hmatch` gives `δu k' = δd k`. The volume `vol_{νΓ'' k'}` equals `vol_{νΓF (δu k')}`, and by `hassoc` the unitary total weight equals the division total weight at `δu k'`. Substituting `δu k' = δd k` makes the two terms equal.
- At unmatched fibre indices the term vanishes by `hd0`, and at unmatched ambient indices by `hu0`.

## Origin

The equality `t_d = t_u / 2` of geometric sides is the geometric half of Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), §4, Lemma 4.6, whose spectral form is `tr(R(φ) I_θ) = (1/2) tr(r(f))`. Clozel obtains it from the matching of stable orbital integrals of associated functions. Here the matching of the total weights is a hypothesis, and the module derives only the bookkeeping: the transport of measures between the centralizers, the regrouping of the unitary side by ambient classes, and the term-by-term comparison of the two sums. The definitions of the total weights are the fibre and Gram-class sums that occur in the Library's expansions of the two geometric sides.
