# Exchange of the tensor comparisons of derived cone triangles of units

The module `Langlands.CategoryTheory.DerivedUnitConeTensorExchange` specializes
the exchange identity `derivedConeTensorHom_exchange_hom₃` (module
`Langlands.CategoryTheory.DerivedConeTensorExchange`) to the derived cone
triangles of whiskered units of adjunctions. It also introduces the property
`IsDegreewiseTensorator`, which states that the tensorator of a functor on
cochain complexes is formed degreewise.

## Section `Degreewise`

Let `C`, `D` be Grothendieck abelian categories with closed braided monoidal
structures whose tensor products are additive in each variable
(`MonoidalPreadditive`).

* **`IsDegreewiseTensorator F`** (definition, a `Prop`). Here `F : C ⥤ D` is
  an additive lax monoidal functor, and the functor
  `F.mapHomologicalComplex (ComplexShape.up ℤ)` that `F` induces on cochain
  complexes carries a lax monoidal structure. The property says: for cochain
  complexes `K`, `L` over `C` and integers `p + q = n`,

  `ι_{p,q} ≫ (μ_{F_cx}(K, L))^n = μ_F(K^p, L^q) ≫ F(ι_{p,q})`,

  where `ι_{p,q}` denotes `HomologicalComplex.ιTensorObj`. On the left it is
  the inclusion of the summand `F(K^p) ⊗ F(L^q)` into
  `(F_cx K ⊗ F_cx L)^n`. On the right it is the inclusion of `K^p ⊗ L^q` into
  `(K ⊗ L)^n`. So in each degree the tensorator of `F_cx` is the tensorator
  of `F` on each summand followed by `F` of the summand inclusion.

  This is the form of the hypotheses `hμ`, `hs`, `hF`, `hF'`, `ht` in the
  module `Langlands.CategoryTheory.MappingConeTensorFunctor`. It is the
  property expected of a tensorator on complexes built degreewise from that
  of `F`. The module does not prove it for any particular structure.

## Section `Exchange`

### Setting

Let `𝒜`, `𝒢`, `𝒮`, `𝒜'`, `𝒢'`, `𝒮'` be categories as above. `𝒜`, `𝒮`,
`𝒜'`, `𝒮'` have derived categories and functorial flat resolutions
(`Abelian.HasFunctorialFlatResolution`). The data are:

* adjunctions `adj : j ⊣ r` with `j : 𝒜 ⥤ 𝒢` and `adj' : j' ⊣ r'` with
  `j' : 𝒜' ⥤ 𝒢'`, and functors `i : 𝒜 ⥤ 𝒮`, `i' : 𝒜' ⥤ 𝒮'`, all additive;
* additive functors `t : 𝒜 ⥤ 𝒜'`, `s : 𝒮 ⥤ 𝒮'`, `g : 𝒢 ⥤ 𝒢'` with a
  natural transformation `a : i ⋙ s ⟶ t ⋙ i'` and a natural isomorphism
  `c : t ⋙ j' ≅ j ⋙ g`;
* lax monoidal structures on `i`, `j`, `i'`, `j'`, `t`, `s`, `g` and on the
  functors they induce on cochain complexes, monoidal ones for `j` and `j'`;
* derived functors `Li`, `Li'` with isomorphisms `αi`, `αi'` relating them
  to `i`, `i'` on the homotopy category, as in the module
  `Langlands.CategoryTheory.DerivedUnitConeTensor`;
* lax monoidal derived functors `Lt`, `Ls` with isomorphisms
  `γt : Q ⋙ Lt ≅ t ⋙ Q` and `γs : Q ⋙ Ls ≅ s ⋙ Q`, where `t`, `s` act
  degreewise; `t` preserves K-injective complexes, `Ls` commutes with shifts
  and `γs.hom` respects the shifts;
* a natural transformation `e_ex : Li ⋙ Ls ⟶ Lt ⋙ Li'`.

Write `T` and `T'` for the derived cone triangles
`DerivedCone.derivedConeTriangle (whiskeredUnit i adj)` and
`DerivedCone.derivedConeTriangle (whiskeredUnit i' adj')` of the whiskered
units `i ⟶ (j ⋙ r) ⋙ i` and `i' ⟶ (j' ⋙ r') ⋙ i'`. Write
`d = unitConeTensorHom adj αi` and `d' = unitConeTensorHom adj' αi'` for their
tensor comparisons, with components `T(X) ⊗ Li(Y) ⟶ T(X ⊗ Y)`. Write `ex` for
the exchange morphism

`DerivedCone.derivedConeTriangleExchange (whiskeredUnit i adj) (whiskeredUnit i' adj') t s a (unitExchangeSnd adj adj' a c) (unitExchange_comm adj adj' a c) γt γs`,

with components `Ls(T(X)) ⟶ T'(Lt X)`. Its second comparison
`DerivedCone.unitExchangeSnd adj adj' a c` is built from `a` and `c` in the
module `Langlands.CategoryTheory.DerivedUnitConeExchange`.

### Hypotheses

* `hs`, `hi`, `hi'`, `ht`, `hg`, `hj`, `hj'`: the functors `s`, `i`, `i'`,
  `t`, `g`, `j`, `j'` satisfy `IsDegreewiseTensorator`.
* `ha`: for objects `X`, `Y` of `𝒜`,
  `μ_s(i X, i Y) ≫ s(μ_i(X, Y)) ≫ a(X ⊗ Y) = (a X ⊗ a Y) ≫ μ_i'(t X, t Y) ≫ i'(μ_t(X, Y))`.
* `hc`: the same identity for `c.inv : j ⋙ g ⟶ t ⋙ j'` with `g`, `j`, `j'` in
  place of `s`, `i`, `i'`.
* `hμs`: for complexes `A`, `B` over `𝒮`,
  `μ_Ls(Q A, Q B) ≫ Ls(μ_Q(A, B)) ≫ γs(A ⊗ B) = (γs A ⊗ γs B) ≫ μ_Q(s A, s B) ≫ Q(μ_{s_cx}(A, B))`.
* `hμt`: the same identity for `Lt`, `γt` and `t`.
* `htflat`: `t` applied degreewise sends K-flat complexes to K-flat
  complexes.
* `he`: for a K-flat complex `P` over `𝒜`, `e_ex(Q P)`, followed by
  `Li'(γt P)` and the identification of `Li'` with `i'` on the K-flat complex
  `t P`, equals `Ls` of the identification of `Li` with `i` on `P`, followed
  by `γs(i P)` and `Q` of `a` applied degreewise to `P`.

### Main result

* **`unitConeTensorHom_exchange_hom₃`** `adj adj' a c αi αi' γt γs e_ex hs hi hi' ht hg hj hj' ha hc hμs hμt htflat he X Y`:
  for all objects `X`, `Y` of `D(𝒜)`, on third vertices,

  `μ_Ls(T(X)₃, Li Y) ≫ Ls(d(X, Y)₃) ≫ ex(X ⊗ Y)₃ = (ex(X)₃ ⊗ e_ex(Y)) ≫ d'(Lt X, Lt Y)₃ ≫ T'(μ_Lt(X, Y))₃`.

### Proof

The proof applies `derivedConeTensorHom_exchange_hom₃` to the chain tensor
data `unitChainTensorData adj` and `unitChainTensorData adj'` (module
`Langlands.CategoryTheory.DerivedUnitConeTensor`), with comparisons `a` and
`b = unitExchangeSnd adj adj' a c`. The hypotheses `hμs`, `hμt`, `htflat`
and `he` are passed through unchanged. The remaining hypothesis `hcone` of
that theorem comes from `mappingConeTriangleExchange_app_tensor_hom₃` (module
`Langlands.CategoryTheory.MappingConeTensorFunctor`), which needs:

1. `hA`, the identity `ha` for `a` applied degreewise with the tensorators on
   complexes. This is `mapHomologicalComplex_μ_comp_app_tensor t s a hs hi hi' ht ha`.
2. `hC`, the same for `c.inv` applied degreewise:
   `mapHomologicalComplex_μ_comp_app_tensor t g c.inv hg hj hj' ht hc`.
3. `hB`, the compatibility of `b` with the chain-level projection morphisms of
   the two unit chain tensor data. This is
   `unitChainB_unitExchangeSnd adj adj' a c hA hC` (module
   `Langlands.CategoryTheory.ProjectionMorphismBaseChange`).

## Provenance

This is an internal result with no counterpart in the literature. It
specializes the exchange identity of
`Langlands.CategoryTheory.DerivedConeTensorExchange` to cones of whiskered
units of adjunctions. Those cones model the vanishing cycles of SGA 7 XIII
(2.1.1)–(2.1.2). The property `IsDegreewiseTensorator` records, as a
hypothesis, how the standard tensorator of a functor on cochain complexes is
built from the tensorator of the functor on objects.
