# Division and unitary centralizers of a regular unitary twisted norm

## Overview

Clozel (1991, §4.3) compares twisted orbital integrals on the Harris division group with orbital integrals on the unitary group `G₀`. In that comparison the Haar measures on the twisted centralizer of a point `δ` and on the centralizer of its norm are chosen to correspond. For the Harris datum this module makes the correspondence concrete. Both groups become the same subgroup of `(𝔸_E ⊗_E A)ˣ` in the real-base tensor coordinates.

Fix a unit `δ` of the division algebra `A` whose twisted norm `a = δ σ(δ⁻¹)` (`twistedNorm`) is regular. Fix a principal point `p` of the norm-one adelic points of `G₀` whose coordinates in `A` are `a`. The common twisted centralizer `C_d` of the norm-one points of the twisted norm fibre of `δ` in the division group is isomorphic, as a topological group, to the centralizer `C(p)` of `p` in the norm-one adelic points of `G₀`. The isomorphism preserves coordinates in `𝔸_E ⊗_E A`. It matches the principal points of the two groups, so a quotient measure on `(Γ_d ∩ C_d) \ C_d` carries over to `(Γ₀ ∩ C(p)) \ C(p)` with the same total volume.

## Setting

`E` is a totally real number field and `F` a totally complex quadratic extension of `E`. `A` is a division ring that is a finite-dimensional central `F`-algebra, with compatible `ℚ`- and `E`-algebra structures, and `ℚ → 𝔸_E` is an algebra. `D : CentralSimpleUnitaryData E F A n` is the unitary datum, with involution `σ` of the second kind.

- `Gd` is the multiplicative group of `A` as a group scheme over `F`, assumed connected reductive (`hG`). `Hd` is its group of adelic points, `Nd` the norm-one subgroup and `Γd` the principal norm-one points.
- `G₀ = D.rationalUnitaryGroupScheme` is the unitary group over `ℚ`, assumed connected reductive (`hG₀`). `N₀` is the norm-one subgroup of its adelic points and `Γ₀` the principal norm-one points.
- `coord = divisionAdelicTensorUnitsEquiv : Hd ≃* (𝔸_E ⊗_E A)ˣ` gives the real-base tensor coordinates of the division group. `unitaryNormOneEquiv D hdiv hG₀ : N₀ ≃* U_𝔸` gives the coordinates of `N₀`, where `U_𝔸` is the unitary subgroup of `(𝔸_E ⊗_E A)ˣ` for the extended involution `s`. `rationalNormOneEquiv D : Γ₀ ≃* U(A, σ)` gives the coordinates of the principal points.
- `δ : Aˣ` has regular twisted norm (instance `Fact (IsRegular F A (twistedNorm δ))`).
- `C_d = divisionNormOneFibreCentralizer D δ` is the subgroup of `Nd` of points whose coordinates lie in the twisted centralizer `K` of `1 ⊗ δ` for `s.inverseUnits`. It is the twisted centralizer of every norm-one point of the fibre of `δ`.
- `p : Γ₀` satisfies `hp : rationalNormOneEquiv D p = twistedNorm δ` in `Aˣ`. In particular the twisted norm of `δ` is unitary.
- `C(p) = twistedCentralizer (MonoidHom.id N₀) p` is the centralizer `{y ∈ N₀ | y⁻¹ p y = p}`.

`Nd`, `N₀` and their subgroups carry the subspace topologies of the adelic group topologies.

## Results

- `divisionUnitaryCentralizerEquiv D hG₀ δ hG p hp : C_d ≃ₜ* C(p)` is the isomorphism of topological groups.
- `unitaryNormOneEquiv_divisionUnitaryCentralizerEquiv` states that the isomorphism preserves coordinates. For `z ∈ C_d`, the coordinates `unitaryNormOneEquiv D hdiv hG₀` of its image equal `coord z`.
- `divisionUnitaryCentralizerEquiv_mem_rational_iff` states that the isomorphism matches principal points. The image of `z ∈ C_d` lies in `Γ₀` if and only if `z ∈ Γd`.
- `exists_isCompatible_divisionUnitaryCentralizer` states that the quotient volumes are equal. Give both quotient spaces measurable structures that are their Borel σ-algebras. Let `μC` be a measure on `C_d`, and let `νΓ` on `(Γ_d ∩ C_d) \ C_d` be compatible (`IsCompatible`) with `μC` and counting measure on `Γ_d ∩ C_d`. Then some measure `νΓ'` on `(Γ₀ ∩ C(p)) \ C(p)` is compatible with the image of `μC` under the isomorphism and counting measure. It satisfies `νΓ' univ = νΓ univ`.

## Proofs

**The division side.** The private isomorphism `divisionCoordinates : Hd ≃ₜ* (𝔸_E ⊗_E A)ˣ` composes `FiniteAlgebraUnits.affinePointsContinuousEquiv`, which identifies `Hd` with `(𝔸_F ⊗_F A)ˣ` as topological groups, with the inverse of `adelicTensorUnitsEquiv` for `divisionTensorAdelesEquiv E F A`. The tensor products carry their module topologies. Its underlying map is `coord` by definition.

A point `x ∈ Hd` with `coord x ∈ K` has norm one. Its coordinates lie in `K`, so by `divisionAdelicTensorUnitsEquiv_involution` the point `x` lies in the twisted centralizer in `Hd` of the point with coordinates `1 ⊗ δ`, for Clozel's adelic involution. `divisionTwistedCentralizer_le_normOne` places this twisted centralizer in `Nd`. Membership of `x ∈ Nd` in `C_d` is membership of `coord x` in `K` by definition. So `divisionCoordinates` restricts to an isomorphism of topological groups `C_d ≃ K`.

**The unitary side.** `N₀` is the whole group of adelic points (`rationalUnitaryNormOneSubgroup_eq_top`, as `A` is a division ring). `AlgebraInvolution.SchemeModel.unitaryAffinePointsContinuousEquiv` and `rationalUnitaryAffinePointsEquiv` identify `N₀` with the unitary units `U₀` of `𝔸_ℚ ⊗_ℚ A`. `adelicTensorUnitsEquiv` for `rationalTensorAdelesEquiv E A` is an isomorphism of topological groups `(𝔸_ℚ ⊗_ℚ A)ˣ ≃ (𝔸_E ⊗_E A)ˣ`. Here `E` is finite over `ℚ` and `A` is finite over `E` (`Module.Finite.trans`). It carries `U₀` onto `U_𝔸` because `rationalTensorAdelesEquiv` intertwines the extended involutions (`rationalTensorAdelesEquiv_baseChange`). The composite `N₀ ≃ₜ* U_𝔸` has the underlying map `unitaryNormOneEquiv` (`unitaryAdelicEquiv_val`).

Let `N` be the twisted norm of `1 ⊗ δ` for `s`. The twisted norm of `δ` is unitary, so `twistedCentralizer_eq_unitaryCentralizer_regularNorm_baseChange` gives `K = U_𝔸 ⊓ centralizer {N}`. The coordinates of `p` are `N`, by `unitaryNormOneEquiv_rational` and `twistedNorm_baseChange`. Since `unitaryNormOneEquiv` is an injective homomorphism, `y⁻¹ p y = p` holds exactly when the coordinates of `y` commute with `N`. Hence `y ∈ C(p)` exactly when the coordinates of `y` lie in `K`. As `K ⊆ U_𝔸`, the isomorphism `N₀ ≃ₜ* U_𝔸` restricts to an isomorphism of topological groups `C(p) ≃ K`.

**The comparison.** `divisionUnitaryCentralizerEquiv` is the composite `C_d ≃ K ≃ C(p)`, and it preserves coordinates by construction. Two private restriction constructions for isomorphisms of topological groups serve both sides. One restricts to a subgroup of a subgroup of the source. The other restricts into a subgroup of the target that lies in a given subgroup.

**Principal points.** A point `z ∈ Nd` is principal exactly when `coord z = 1 ⊗ g` for a unit `g` of `A`. This uses `divisionAdelicTensorUnitsEquiv_rational` and `divisionRationalUnitsEquiv`. A point `y ∈ N₀` is principal exactly when its coordinates are `1 ⊗ g` for a unit `g` of `A`. The forward direction is `unitaryNormOneEquiv_rational`. For the converse, `1 ⊗ g` is unitary, and `leftGram_baseChangeUnit` with the injectivity of `A → 𝔸_E ⊗_E A` shows that `g` is unitary. Then `mem_rationalSubgroup_iff_unitaryAdelicEquiv` applies. Since the isomorphism preserves coordinates, it matches principal points.

**Volumes.** `exists_isCompatible_count_map` transports a compatible quotient measure along an isomorphism of topological groups that matches the given subgroups. It keeps the total mass.

## Origin

Clozel (1991, §4.3) matches the twisted centralizer of `δ` with the centralizer of its norm, an inner form, and chooses corresponding Haar measures. For the Harris datum with regular twisted norm, this module derives that correspondence concretely. Both centralizers are the twisted centralizer `K` of `1 ⊗ δ` in `(𝔸_E ⊗_E A)ˣ`, and the identification uses the Library's `twistedCentralizer_eq_unitaryCentralizer_regularNorm_baseChange` (`HarrisClozelRegularNormBaseChange`). The explicit isomorphism and the matching of principal points are not in Clozel's text.
