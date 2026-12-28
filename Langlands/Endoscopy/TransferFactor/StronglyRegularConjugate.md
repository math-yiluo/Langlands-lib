# Strong regularity is preserved by stable conjugacy

Module `Langlands.Endoscopy.TransferFactor.StronglyRegularConjugate`.

Throughout, `F` is a field, `K` a separable closure of `F`, and `G` a smooth affine group
scheme over `F`. A point `γ ∈ G(F)` is strongly regular in the sense of
`IsStronglyRegularPoint F K γ` (module `Langlands.Endoscopy.TransferFactor.RelativeStatements`)
when its centralizer in `G(K)` is the group `T(K)` of `K`-points of a maximal torus `T` of `G`
defined over `F`. This condition expresses on `K`-points the maximal torus centralizer
criterion for strongly regular semisimple elements used by Langlands–Shelstad,
*On the definition of transfer factors* (Math. Ann. 278, 1987).

## Statements

- Given a maximal torus `i : T → G` over `F` and `x ∈ G(K)` with
  `x⁻¹ σ(x) ∈ i(T(K))` for every `σ ∈ Aut(K/F)`, the lemma
  `exists_isMaximalTorus_conj` gives a maximal torus `j : T → G`
  over `F`, with the same torus `T`, such that `j(t) = x i(t) x⁻¹` for every `t ∈ T(K)`.
- If `δ ∈ G(F)` is strongly regular, `δ₀ ∈ G(F)` and `x δ x⁻¹ = δ₀` for some `x ∈ G(K)`,
  then `IsStronglyRegularPoint.of_conj` gives strong regularity of `δ₀`.

The centralizer of `δ₀` in `G(K)` is `x i(T(K)) x⁻¹`. The conjugate embedding descends
to `F` because `x⁻¹ σ(x)` lies in the commutative group `i(T(K))`.

## Proofs

`exists_isMaximalTorus_conj`. Let `g` be the `K`-point of the base change `G_K` corresponding
to `x` (through `basePoints`). For `σ ∈ Aut(K/F)`, transporting the homomorphism
`f = Int(g) ∘ i_K : T_K → G_K` by `σ` gives
`Int(σ(g)) ∘ i_K` (`descent_conjugate_inclusion`, `descentBaseChangeIso_naturality`). By
hypothesis `σ(g) = g · i_K(τ)` for a `K`-point `τ` of `T_K`, and conjugation by `i_K(τ)` is
trivial on the commutative group `T_K` (`inclusion_innerIso_mul`). So `f` descends to a
homomorphism `j : T → G` over `F` with `j_K = f` (`Descent.GaloisHom.hom`,
`Descent.GaloisHom.baseChange_hom`, module `Langlands.GroupScheme.Descent.GaloisHom`).

The base change `i_K` is a maximal torus of `G_K` (`maximalTorusBaseChange`, which uses that
`G` is smooth and affine), and so is `f = i_K ≫ Int(g)` (`IsMaximalTorus.comp_iso`). Closedness
descends along the faithfully flat map `Spec K → Spec F`
by `IsClosedSubgroup.of_baseChange_of_isAffine` (the torus `T` is affine by
`SplittingAssembly.isAffine_of_isTorus`). Maximality descends as well
(`IsMaximalTorus.of_baseChange`). On `K`-points, `j(t) = x i(t) x⁻¹` follows from
`basePoints_comp_baseChange` and `basePoints_comp_baseChange_innerIso`.

`IsStronglyRegularPoint.of_conj`. Let `i : T → G` be the maximal torus whose `K`-points are the
centralizer of `δ`. Applying `σ ∈ Aut(K/F)` to `x δ x⁻¹ = δ₀`, and using that `δ` and `δ₀` are
fixed by `σ` (`GaloisPoint.conjugate_extend`), gives `σ(x) δ σ(x)⁻¹ = x δ x⁻¹`, so
`x⁻¹ σ(x)` centralizes `δ` and lies in `i(T(K))`. Let `j` be the maximal torus of
`exists_isMaximalTorus_conj`. An element `g ∈ G(K)` commutes with `δ₀ = x δ x⁻¹` exactly when
`x⁻¹ g x` commutes with `δ`, that is, when `x⁻¹ g x = i(t)` for some `t ∈ T(K)`, that is, when
`g = x i(t) x⁻¹ = j(t)`. So the centralizer of `δ₀` in `G(K)` is `j(T(K))`.
