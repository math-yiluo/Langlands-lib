# Products of points of two parabolics with a common Levi that normalize the Levi

This module proves the structural proposition
`RepresentedSameLeviNormalizerStatement` (module
`LeviSupercuspidalAssociationHomReduction`) unconditionally, as the theorem
`representedSameLeviNormalizer`. It is used in the proof of the implication
(i) ⇒ (ii) of the Theorem of Renard VI.5.4.

## The statement

For every field `k`, every connected reductive `G` over `k`, and two actual
parabolics `p : P ⟶ G` and `p' : P' ⟶ G` with rational Levis `l : M ⟶ P`,
`l' : M ⟶ P'` and the same Levi embedding `l' ≫ p' = l ≫ p`: if `a ∈ P(k)`, `b ∈ P'(k)`
and conjugation by `a * b` restricts to an automorphism `σ` of `M`
(`σ.hom ≫ l ≫ p = l ≫ p ≫ (G.innerIso (a * b)).hom`), then `a * b ∈ M(k)`.
In the notation for parabolics of Renard V.4, this gives
`P(k) P'(k) ∩ N_G(M)(k) ⊆ M(k)` for `P, P' ∈ P(M)`. The Lean proof over
an arbitrary field uses the dynamic description of parabolics and Levis.

## Proof

1. `cocharacter_point_mem_centralizer`: every point `s ≫ χ` of a cocharacter
   `χ : 𝔾_m → G` lies in the dynamic centralizer `Z_G(χ)`, because the points of
   `𝔾_m` commute.
2. `mem_pointImage_levi_of_mem_parabolic_of_normalizes`: a point `y ∈ P(k)` that
   normalizes the rational Levi `M` lies in `M(k)`. The published
   `DynamicLeviConjugacy.exists_cocharacter_parabolic_levi` (with the proved
   `parabolicDynamic` and `dynamicGeometricUnipotentRadical`) gives a cocharacter
   `χ` with `P = P_G(χ)` and `M = Z_G(χ)` on every test scheme. The proved
   `splitComponentStatement` gives a split component `a : A → M`, and
   `IsSplitComponent.exists_cocharacter_factor_of_dynamicCentralizer` factors `χ`
   through it. By `IsSplitComponent.isNormalizingPoint_of_normalizes`, `y`
   normalizes the split torus `a ≫ l ≫ p`. Since `y ∈ P_G(χ)`, the published
   `IsSplitSubtorus.mem_centralizer_of_mem_parabolic` puts `y` in `Z_G(χ) = M`.
3. `mul_mem_pointImage_of_normalizes`: in the situation of the statement,
   `a * b ∈ P'(k)`. Take `χ` with `P = P_G(χ)` and `M = Z_G(χ)`. Let `e` be an orbit
   extension of `a` to `𝔸¹` with value `a₀` at zero (`Dynamic.hasLimit_limit`). Then
   `a₀ ∈ Z_G(χ) = M` (`Dynamic.limit_mem_centralizer`, using that the affine `G` is
   separated). On `𝔾_m`, the point `a⁻¹ χ(t) a χ(t)⁻¹` equals
   `b · (y⁻¹ χ(t) y) · b⁻¹ · χ(t)⁻¹` with `y = a * b`. Each factor lies in `P'`,
   because `b ∈ P'(k)`, `χ(t) ∈ M ⊆ P'`, and `y` normalizes `M` (from `σ` via
   `inv_comp_eq_comp_innerIso_inv` and the published `comp_innerIso_hom`).
   The constant family of a base point is identified by `comp_eq_constantPoint`.
   So the `𝔸¹`-point `a⁻¹ · e` restricts on `𝔾_m` to a point of the closed subgroup
   `P'`. The published `AffineLine.exists_lift_of_unitInclusion` makes the whole
   `𝔸¹`-point factor through `P'`. Evaluating at zero gives `a⁻¹ a₀ ∈ P'(k)`, hence
   `a ∈ P'(k)` and `a * b ∈ P'(k)`.
4. `representedSameLeviNormalizer`: apply step 3, then step 2 to `P'` and its Levi
   `l'`, transporting the normalizing equation along `l' ≫ p' = l ≫ p`.

`leviSupercuspidalAssociationHom_of_filtration` composes this theorem with
`leviSupercuspidalAssociationHom_of_inputs` to deduce (i) ⇒ (ii) of Renard
VI.5.4 from the filtration statement of VI.5.3 (iii),
`LeviJacquetInductionSupercuspidalFiltrationStatement`.

The proofs use only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`, as reported by the Lean inspection of `representedSameLeviNormalizer`.
