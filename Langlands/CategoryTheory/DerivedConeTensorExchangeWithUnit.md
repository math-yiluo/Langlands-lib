# Exchange of the tensor comparisons of derived cone triangles via computation units

## Setting

The setting is that of the module `Langlands.CategoryTheory.DerivedConeTensorExchange`.
`C`, `D`, `C'`, `D'` are Grothendieck abelian categories with closed braided
monoidal structures whose tensor products are additive in each variable, with
derived categories and functorial flat resolutions. `τ : F ⟶ G` and
`τ' : F' ⟶ G'` are natural transformations of additive functors with derived
cone triangles `T = DerivedCone.derivedConeTriangle τ` and
`T' = DerivedCone.derivedConeTriangle τ'`. `tt : ChainTensorData τ` and
`tt' : ChainTensorData τ'` are chain tensor data.

This module identifies the functors `Λ : D(C) ⥤ D(D)` and `Λ' : D(C') ⥤ D(D')`
with `F` and `F'` on all complexes, not only on K-flat ones. The data are
isomorphisms `α : Q ⋙ Λ ≅ F ⋙ Q` and `α' : Q ⋙ Λ' ≅ F' ⋙ Q`, with `F` and
`F'` applied degreewise. The tensor comparisons are
`d = derivedConeTensorHom tt Λ e` and `d' = derivedConeTensorHom tt' Λ' e'`
(module `Langlands.CategoryTheory.DerivedConeTensor`), where
`e = Functor.isoWhiskerLeft (CochainComplex.ιKFlat C) α` is the restriction of
`α` to K-flat complexes, and likewise for `e'`.

For the exchange, `t : C ⥤ C'` and `s : D ⥤ D'` are additive. The comparisons
`a : F ⋙ s ⟶ t ⋙ F'` and `b : G ⋙ s ⟶ t ⋙ G'` satisfy `s(τ) ≫ b = a ≫ τ'(t)`
(hypothesis `comm`). The derived functors `Lt`, `Ls` come with isomorphisms
`γt : Q ⋙ Lt ≅ t ⋙ Q` and `γs : Q ⋙ Ls ≅ s ⋙ Q`. `Ls` commutes with shifts and
`γs.hom` respects the shifts. The exchange is
`ex = DerivedCone.derivedConeTriangleExchangeWithUnit τ τ' t s a b comm γt γs`
(module `Langlands.CategoryTheory.DerivedConeExchangeWithUnit`). It is
characterized by its compatibility with the computation units on every complex,
so `t` does not have to preserve K-injective complexes. Lax monoidal structures
are given on `Ls`, `Lt` and on `t`, `s` applied degreewise to cochain complexes,
together with a natural transformation `e_ex : Λ ⋙ Ls ⟶ Lt ⋙ Λ'`.

## Results

Bookkeeping lemmas in a monoidal category (section `Algebra`):
`comp_comp_eq_of_eq_comp_inv` cancels an inverse at the end of a composite;
`coneUnit_tensor_paste`, `coneUnit_tensor_resolution_paste` and
`exchange_rhs_unit_aux` paste the commutative squares used below. Their
statements involve only abstract morphisms, so they are applied by `exact`
without rewriting inside large terms.

The tensor comparison on arbitrary complexes (section `Unit`):

* `coneUnitApp_whiskerRight_derivedConeTensorHom_hom₃_kFlat K P`: for a complex `K`
  and a K-flat complex `P`,
  `(coneUnitApp τ K).hom₃ ▷ Λ(Q P) ≫ d(Q K, Q P).hom₃` equals
  `Q(cone τ_K) ◁ eApp Λ e P ≫ (chainConeTensorHom tt K P).hom₃ ≫ T((μIsoKFlat K P).inv).hom₃`.
  Here `coneUnitApp τ K` is the computation unit from the image under `Q` of the
  mapping cone triangle of `τ_K` to `T(Q K)`.
* `coneUnitApp_whiskerRight_derivedConeTensorHom_hom₃ K P`: for arbitrary complexes
  `K` and `P`,
  `(coneUnitApp τ K).hom₃ ▷ Λ(Q P) ≫ d(Q K, Q P).hom₃ ≫ T(μ_Q(K, P)).hom₃ = Q(cone τ_K) ◁ α(P) ≫ (chainConeTensorHom tt K P).hom₃`.

The exchange (section `Exchange`) assumes the following.

* `hcone`: the chain-level compatibility of the exchange of mapping cones with the
  cone tensor comparisons. It is the same hypothesis as in
  `Langlands.CategoryTheory.DerivedConeTensorExchange`.
* `hμs`, `hμt`: the comparison isomorphisms are monoidal on all complexes:
  `μ_Ls(Q A, Q B) ≫ Ls(μ_Q(A, B)) ≫ γs(A ⊗ B) = (γs A ⊗ γs B) ≫ μ_Q(s A, s B) ≫ Q(μ_s(A, B))`,
  and likewise for `Lt`, `γt`, `t`.
* `he`: for every complex `P`,
  `e_ex(Q P) ≫ Λ'(γt P) ≫ α'(t P) = Ls(α P) ≫ γs(F P) ≫ Q(a_P)`.

Results:

* `derivedConeTensorHom_exchangeWithUnit_hom₃_kInjective_kFlat I P`: the main
  identity below at `X = Q I` and `Y = Q P`, for a K-injective complex `I` and a
  K-flat complex `P`.
* `derivedConeTensorHom_exchangeWithUnit_hom₃ X Y`: for all `X`, `Y` in `D(C)`,
  `μ_Ls(T(X)₃, Λ Y) ≫ Ls(d(X, Y).hom₃) ≫ ex(X ⊗ Y).hom₃ = (ex(X).hom₃ ⊗ e_ex(Y)) ≫ d'(Lt X, Lt Y).hom₃ ≫ T'(μ_Lt(X, Y)).hom₃`.

There is no hypothesis that `t` preserves K-injective complexes or that `t`
preserves K-flat complexes. This is what distinguishes this module from
`derivedConeTensorHom_exchange_hom₃` in
`Langlands.CategoryTheory.DerivedConeTensorExchange`. It applies, for instance,
to restriction of scalars, which in general preserves neither.

## Proof

`coneUnitApp_whiskerRight_derivedConeTensorHom_hom₃_kFlat` replaces `K` by its
K-injective resolution `ρ : K ⟶ I`. On K-injective complexes the computation
unit is invertible and `d` is described by `chainConeTensorHom`. Naturality of
`d` and of `chainConeTensorHom` along `ρ` transports the identity to `K`
(`coneUnit_tensor_paste`). The map `T(Q ρ)` is an isomorphism, which supplies
the monomorphism hypothesis of that lemma. The general version
replaces `P` by a K-flat resolution `π : Fl ⟶ P`, which is a quasi-isomorphism.
Localization sends `π` to an isomorphism `Q π`, and `Λ` and tensoring on the left
by `Q(cone τ_K)`, the image of the mapping cone of the degreewise transformation
at `K`, preserve it, so `Q(cone τ_K) ◁ Λ(Q π)` is an epimorphism. It combines
the K-flat case with
naturality of the tensorator of `Q` and of `α`
(`coneUnit_tensor_resolution_paste`).

For the exchange, the K-injective/K-flat case follows the proof of
`derivedConeTensorHom_exchange_hom₃_kInjective_kFlat` in
`Langlands.CategoryTheory.DerivedConeTensorExchange`. Wherever that proof
used that `t I` is K-injective and `t P` is K-flat, this proof uses the
computation units on the target side instead (via
`coneUnitApp_whiskerRight_derivedConeTensorHom_hom₃` for `τ'` and
`derivedConeTriangleExchangeWithUnit_comp_unit_app`), assembled by
`exchange_rhs_unit_aux`. The general case reduces to this one by essential
surjectivity of K-injective complexes on the first variable and of K-flat
complexes on the second, with naturality of all the maps involved.

## Provenance

Internal. The tensor comparison of the cone of a natural transformation and its
compatibility with exchanges are internal work toward the coefficient-ring
tensor compatibility `IsVanishingBaseLineTwistCoefficient` (module
`Langlands.Correspondence.Laumon.LocalFourierBaseChange`). SGA 7 II, Exposé XIII
(2.1.2.4), p. 100, is the source of the specialization triangle, whose third
vertex is the complex of vanishing cycles. G. Laumon, *Transformation de
Fourier, constantes d'équations fonctionnelles et conjecture de Weil*, Publ.
Math. IHÉS 65 (1987), (2.5.2), p. 165, compares the three local Fourier
transforms with extension of the finite base field; it is the base-change
context of the statement served here, not a source of these identities.
