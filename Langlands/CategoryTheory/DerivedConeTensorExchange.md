# Exchange of the tensor comparisons of derived cone triangles

## Setting

Let `C`, `D`, `C'`, `D'` be Grothendieck abelian categories with closed
braided monoidal structures whose tensor products are additive in each
variable (`MonoidalPreadditive`), with derived categories and functorial flat
resolutions (`Abelian.HasFunctorialFlatResolution`). Let `τ : F ⟶ G` be a
natural transformation of additive functors `C ⥤ D` and `τ' : F' ⟶ G'` one of
additive functors `C' ⥤ D'`, with derived cone triangles
`T = DerivedCone.derivedConeTriangle τ` and `T' = DerivedCone.derivedConeTriangle τ'`
(module `Langlands.CategoryTheory.DerivedConeTriangle`).

The data are the following.

* Chain tensor data `tt : ChainTensorData τ` and `tt' : ChainTensorData τ'`,
  with functors `Λ : D(C) ⥤ D(D)`, `Λ' : D(C') ⥤ D(D')` and isomorphisms `e`,
  `e'` identifying them with `F`, `F'` on K-flat complexes. From these the
  module `Langlands.CategoryTheory.DerivedConeTensor` builds the tensor
  comparisons `d = derivedConeTensorHom tt Λ e`, with components
  `T(X) ⊗ Λ(Y) ⟶ T(X ⊗ Y)`, and `d' = derivedConeTensorHom tt' Λ' e'`.
* A square of additive functors `t : C ⥤ C'` and `s : D ⥤ D'`, with
  `a : F ⋙ s ⟶ t ⋙ F'` and `b : G ⋙ s ⟶ t ⋙ G'` such that
  `s(τ) ≫ b = a ≫ τ'(t)` (hypothesis `comm`). The functor `t` preserves
  K-injective complexes. Derived functors `Lt`, `Ls` come with isomorphisms
  `γt : Q ⋙ Lt ≅ t ⋙ Q` and `γs : Q ⋙ Ls ≅ s ⋙ Q` (with `t`, `s` applied
  degreewise). `Ls` commutes with shifts and `γs.hom` respects the shifts.
  The module `Langlands.CategoryTheory.DerivedConeExchange` builds from
  these the exchange morphism
  `ex = DerivedCone.derivedConeTriangleExchange τ τ' t s a b comm γt γs`,
  with components `Ls(T(X)) ⟶ T'(Lt X)`.
* Lax monoidal structures on `Ls`, `Lt` and on the degreewise functors of
  `t` and `s` on cochain complexes, and a natural transformation
  `e_ex : Λ ⋙ Ls ⟶ Lt ⋙ Λ'`.

## Hypotheses

The section `Exchange` assumes the following.

* `hcone`: the chain-level version of the main result. For complexes `K`,
  `P` over `C`, both sides are morphisms with source
  `s(cone(τ_K)) ⊗ s(F P)` and target `cone(τ'_{t(K ⊗ P)})`, the mapping
  cone of `τ'` at `t(K ⊗ P)` (all functors applied degreewise). The first
  side applies the tensorator of `s` to reach `s(cone(τ_K) ⊗ F P)`, then
  `s` applied to the cone tensor comparison
  `cone(τ_K) ⊗ F P ⟶ cone(τ_{K ⊗ P})` (Mathlib's
  `CochainComplex.mapBifunctorMappingCone₁Iso` followed by the map of
  mapping cones given by `(tt.a K P, tt.b K P)`), and then the third
  component of the exchange of mapping cones
  (`mappingConeTriangleExchange`) at `K ⊗ P`. The second side starts with
  the tensor product of the third component of the exchange at `K` with
  `a_P`, followed by the primed cone tensor comparison for `τ'` at
  `(t K, t P)` (built in the same way from `tt'`), and then the map of
  mapping cones induced by the tensorator `t K ⊗ t P ⟶ t(K ⊗ P)`.
* `hμs`, `hμt`: the comparison isomorphisms are monoidal. That is,
  `μ_Ls(Q A, Q B) ≫ Ls(μ_Q(A, B)) ≫ γs(A ⊗ B) = (γs A ⊗ γs B) ≫ μ_Q(s A, s B) ≫ Q(μ_s(A, B))`,
  and likewise for `Lt`, `γt` and `t`.
* `htflat`: `t` carries K-flat complexes to K-flat complexes.
* `he`: `e_ex` is compatible with `e`, `e'`, `γs`, `γt` and `a` on K-flat
  complexes `P`:
  `e_ex(Q P) ≫ Λ'(γt P) ≫ e'(t P) = Ls(e P) ≫ γs(F P) ≫ Q(a_P)`.

## Main result

* `derivedConeTensorHom_exchange_hom₃ X Y`: for all objects `X`, `Y` of
  `D(C)`, on third vertices,

  `μ_Ls(T(X)₃, Λ Y) ≫ Ls(d(X, Y)₃) ≫ ex(X ⊗ Y)₃ = (ex(X)₃ ⊗ e_ex(Y)) ≫ d'(Lt X, Lt Y)₃ ≫ T'(μ_Lt(X, Y))₃`.

  So the exchange morphism carries the tensor comparison of `τ` to that of
  `τ'`.
* `derivedConeTensorHom_exchange_hom₃_kInjective_kFlat I P`: the same identity
  at `X = Q I`, `Y = Q P` for a K-injective complex `I` and a K-flat complex
  `P`.

## Auxiliary results

* `sourceBifunctor_hom₃_naturality`: for any natural transformation
  `d : sourceBifunctor τ Λ ⟶ targetBifunctor τ`, naturality of its third
  components in both variables at once:
  `d(X, Y)₃ ≫ T(f ⊗ g)₃ = (T(f)₃ ⊗ Λ g) ≫ d(X', Y')₃`.
* `chainConeTensorHom_hom₃` and `dChainApp_hom₃`: the third components of
  `chainConeTensorHom` and `dChainApp` (module
  `Langlands.CategoryTheory.DerivedConeTensor`) written out as composites.
* Lemmas about composites in an arbitrary category or monoidal category:
  `map_comp₃_eq`, `map_comp₄_eq`, `map_comp_eq_of_eq`, `Langlands.DerivedCone.paste₃`,
  `hom₃_naturality`, `whiskerRight_tensorHom_aux`, `whiskerLeft_tensorHom_aux`,
  `μ_map_whisker_aux` (naturality of a tensorator, with the tensor product of
  morphisms written as two whiskerings). `exchange_lhs_aux` and
  `exchange_rhs_aux` assemble the source and target sides of the main
  identity from equations between abstract morphisms.

## Proof

*At K-injective and K-flat complexes.* Let `I` be K-injective and `P` K-flat.
The tensorator `μ_Q(I, P)` is an isomorphism (`isIso_μ_of_kFlat_right`), so
both sides may be composed with the isomorphism
`T'(Lt(μ_Q(I, P)))₃ ≫ T'(γt(I ⊗ P))₃` and compared there. By
`derivedConeTensorHom_app_app`, `dChainApp_hom₃` and `chainConeTensorHom_hom₃`,
the component `d(Q I, Q P)₃` is a composite of chain-level maps followed by
the cone comparison `coneUnitApp τ (I ⊗ P)`.

The source side is then computed by `exchange_lhs_aux` from:

* naturality of `ex` at `μIsoKFlat⁻¹`;
* the compatibility of `ex` with the cone comparisons on complexes
  (`derivedConeTriangleExchangeWithUnit_comp_unit_app`, through
  `derivedConeTriangleExchangeWithUnit_eq`, since `t` preserves K-injective
  complexes);
* naturality of `γs`;
* `μ_map_whisker_aux` for `Ls`;
* `hμs`.

The target side is computed by `exchange_rhs_aux` from:

* `hμt` mapped by `T'`;
* `sourceBifunctor_hom₃_naturality` for `d'` at `(γt I, γt P)`;
* the same expansion of `d'(Q(t I), Q(t P))₃`;
* naturality of `coneUnitApp τ'` at the tensorator of `t`;
* `derivedConeTriangleExchange_app_hom₃`;
* `he`;
* naturality of `μ_Q`;
* `hcone`.

The two results have the same right-hand side.

*Everywhere.* Both sides of the main identity are families of morphisms
between the bifunctors `(X, Y) ↦ Ls(T(X)₃) ⊗ Ls(Λ Y)` and
`(X, Y) ↦ T'(Lt(X ⊗ Y))₃`, natural in each variable. For the left side this
follows from naturality of `μ_Ls`, of `d` (`map_app_app_naturality_left`,
`map_app_app_naturality_right`) and of `ex`. For the right side it follows
from naturality of `ex`, `e_ex`, `d'` and `μ_Lt`. In each of the four cases
the three squares are pasted by `Langlands.DerivedCone.paste₃`. The localization functors on
K-injective complexes and on K-flat complexes are essentially surjective, so
`eq_of_naturality₂` (module `Langlands.CategoryTheory.DerivedUnitConeTensor`)
extends the identity from the case above to all `X`, `Y`.

The core lemma raises `maxHeartbeats` to `1000000`. Its elaboration exceeds
the default limit.

## Provenance

This is an internal result with no counterpart in the literature. It is the
categorical form of the statement that the comparisons of
`Langlands.CategoryTheory.DerivedConeTensor` are compatible with a change of
categories along lax monoidal functors. Those comparisons relate a cone of
a morphism of derived functors with its twists by tensor products; the
vanishing cycles of SGA 7 XIII (2.1.1)–(2.1.2) are such a cone.
