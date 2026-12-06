# Tensor comparisons of specialization cone triangles and change of coefficients

Module `Langlands.Correspondence.Laumon.SpecializationConeCoefficientTensor`,
namespace `Langlands.Henniart.Laumon`.

## Setting

`Λ`, `Λ'` are commutative monoid objects in condensed abelian groups, and
`a : Λ ⟶ Λ'` is a morphism of monoid objects. On a scheme `Z`, `coefficientMap a Z`
is the induced morphism of the rings of pro-étale modules. `Mod.comap` is
restriction of scalars along it, and `Mod.extendScalars` is extension of scalars.
`D(-)` is the functor induced on derived categories and `L(-)` the left derived
functor. For `i : S ⟶ T` and `j : G ⟶ T`, `genUnit Λ i j` is the whiskered unit
`i^* ⟶ i^* j_* j^*` of the adjunction `j^* ⊣ j_*`. Its derived cone triangle
`T_Λ(K)` (`derivedConeTriangle`) is the image in the derived category of the
mapping-cone triangle of `i^* I ⟶ i^* j_* j^* I` for a K-injective representative
`I` of `K`: `Li^* K ⟶ R(i^* j_* j^*)K ⟶ T_Λ(K)₃ ⟶ Li^* K[1]`. For weakly étale `j`,
where `j^*` preserves K-injective complexes, the Library identifies its second vertex
with `Li^* Rj_* Lj^* K` (module `DerivedUnitCone`). The construction is motivated by
the specialization triangle of a scheme over a henselian trait, SGA 7 XIII (2.1.2.4),
p. 100, with third vertex the vanishing cycles `RΦ(K)`. Its tensor comparison
`DerivedTensorCone.unitConeTensorHom` (module `DerivedUnitConeTensor`) is a map of
triangles `T_Λ(K) ⊗ Li^* W ⟶ T_Λ(K ⊗ W)`, natural in `K` and `W`. Write `d_Λ(K, W)`
for its third component.

The derived categories carry the monoidal structure of the derived tensor product
given by instance search, in a context without the instance
`isCommMonObj_condensedRingObj_symmetric`.

## Definition

* `derivedRestrictionLaxMonoidal a Z`: the lax monoidal structure of the derived
  restriction of scalars `D(Mod.comap (coefficientMap a Z))`. It is
  `DerivedTensorCone.derivedComapLaxMonoidal` (module `DerivedRestrictScalarsLax`),
  the structure of the right adjoint of the monoidal derived extension of scalars
  by doctrinal adjunction. The commutativity of the coefficient rings is supplied
  by `isCommMonObj_condensedRingObj_symmetric` (module `RegularHomComap`), stated
  for the symmetric braiding of sheaves. The statement of
  `specializationConeRestriction_tensor_hom₃` uses this structure for `Z = S` and
  `Z = T`.

## Restriction of scalars and pullback

For `p : U ⟶ V`, `comapUpperStarIso a p : p^*_{Λ'} ⋙ Res_U ≅ Res_V ⋙ p^*_Λ` is the
commutation of restriction of scalars with pullback of modules. Restriction of
scalars is lax monoidal by `Mod.comapLaxMonoidal`.

* `isDegreewiseTensorator_comap a Z`: the tensorator of restriction of scalars on
  cochain complexes, the lax structure `Functor.LaxComplex.mapCochainComplexLax`, is
  built degreewise from the tensorator of `Mod.comap`.
* `isMonoidal_comapUpperStarIso_hom a p`: `(comapUpperStarIso a p).hom` is a monoidal
  natural transformation.
* `comapUpperStarIso_hom_tensor a p A B`: the same compatibility written out:
  `μ_{Res_U}(p^* A, p^* B) ≫ Res_U(μ_{p^*}(A, B)) ≫ c(A ⊗ B)` equals
  `(c(A) ⊗ c(B)) ≫ μ_{p^*}(Res_V A, Res_V B) ≫ p^*(μ_{Res_V}(A, B))`, where
  `c = (comapUpperStarIso a p).hom`.

## Cone triangles

* `specializationConeRestriction_tensor_hom₃ a i j X Y`: write
  `Res_Z = D(Mod.comap (coefficientMap a Z))`, with the lax structures
  `derivedRestrictionLaxMonoidal`, and `e = specializationConeRestriction a i j`, the
  map of triangles `Res_S(T_{Λ'}(X)) ⟶ T_Λ(Res_T X)` (module
  `SpecializationConeRestriction`). Then, on third vertices,
  `μ_{Res_S}(T_{Λ'}(X)₃, Li^* Y) ≫ Res_S(d_{Λ'}(X, Y)) ≫ e(X ⊗ Y)₃` equals
  `(e(X)₃ ⊗ r(Y)) ≫ d_Λ(Res_T X, Res_T Y) ≫ T_Λ(μ_{Res_T}(X, Y))₃`, where
  `r = (restrictionUpperStarIso a i).hom` is the comparison
  `Res_S(Li^*_{Λ'} Y) ⟶ Li^*_Λ(Res_T Y)`.
* `specializationConeExtendScalars_tensor_hom₃ a i j K W`, for `j` weakly étale:
  write `E_Z = L(Mod.extendScalars (coefficientMap a Z))`, `δ_Z` for the components of
  its tensor comparison `derivedExtendScalarsTensorIso a Z`, `E_Z(A ⊗ B) ⟶ E_Z A ⊗ E_Z B`,
  and `x = specializationConeExtendScalars a i j`, the map of triangles
  `E_S(T_Λ(K)) ⟶ T_{Λ'}(E_T K)` (module `SpecializationConeExtendScalars`). Then,
  on third vertices,
  `E_S(d_Λ(K, W)) ≫ x(K ⊗ W)₃ ≫ T_{Λ'}(δ_T(K, W))₃` equals
  `δ_S(T_Λ(K)₃, Li^* W) ≫ (x(K)₃ ⊗ u(W)) ≫ d_{Λ'}(E_T K, E_T W)`, where
  `u = (derivedUpperStarExtendScalarsIso a i).hom` is the pullback comparison
  `E_S(Li^*_Λ W) ⟶ Li^*_{Λ'}(E_T W)`.

## Proof

`isDegreewiseTensorator_comap` holds because `mapCochainComplexLax` is defined
degreewise (`Functor.LaxComplex.ιTensorObj_chainTensor_f`).

`isMonoidal_comapUpperStarIso_hom`: the inverse `(comapUpperStarIso a p).inv` is the
mate (`mateEquiv_pullIso_hom`) of the forward commutation `(pullIso a p).hom` of extension of
scalars with pullback along the adjunctions `Ext ⊣ Res`. These adjunctions are
monoidal (`Mod.isMonoidal_extendRestrictAdjunction`) and `pullIso a p` is monoidal
(`isMonoidal_pullIso_hom`), so the mate `(comapUpperStarIso a p).inv` is monoidal. Hence so is its inverse
`(comapUpperStarIso a p).hom`.
`comapUpperStarIso_hom_tensor` unfolds the `tensor` field of this instance.

`specializationConeRestriction_tensor_hom₃` applies
`DerivedTensorCone.unitConeTensorHom_exchangeWithUnit_hom₃` (module
`DerivedUnitConeTensorExchangeWithUnit`) to the adjunctions `j^* ⊣ j_*` for `Λ'` and
`Λ`, with the functors `t = Res_T`, `s = Res_S`, `g = Res_G` on modules and the
comparisons `(comapUpperStarIso a i).hom` and `(comapUpperStarIso a j).symm`. Its
exchange of cone triangles is `specializationConeRestriction a i j` by definition.
The hypotheses are discharged as follows:

- the degreewise tensorators: `isDegreewiseTensorator_comap` and
  `isDegreewiseTensorator_upperStar` (module `ChartConeTensorExchange`);
- the compatibilities of the comparisons with the tensorators:
  `comapUpperStarIso_hom_tensor` for `i` and `j`;
- the tensorators of `Res_S` and `Res_T` on images of complexes:
  `derivedComapLaxMonoidal_μ_Q`;
- the realization of `restrictionUpperStarIso a i` on complexes:
  `fstRealization_restrictionUpperStarIso`.

`specializationConeExtendScalars_tensor_hom₃` applies
`pushHomOfComapIso_tensor_comparison` (module `PushHomTensorComparison`) to the
adjunctions `E_T ⊣ Res_T` and `E_S ⊣ Res_S` (`coefficientAdjunction`), the
restriction isomorphism of third vertices `specializationConeThirdRestrictionIso`
and `restrictionUpperStarIso a i`. Its inputs are the following:

- the tensorators of `Res_T` and `Res_S` are the transposes of the cotensorators of
  `E_T` and `E_S`, by definition of `derivedComapLaxMonoidal`;
- `d_Λ` is natural in both variables (`tensorComparison_hom₃_naturality`);
- the compatibility of the restriction isomorphisms with `d_Λ` and `d_{Λ'}` is
  `specializationConeRestriction_tensor_hom₃`.

The lemma's mate of the third-vertex restriction isomorphism is `x(K)₃`, by
`specializationConeExtendScalars_hom₃_eq_pushHom`. The inverse mate correspondence
`(mateEquiv adjT adjS).symm` of the adjunctions `adjT = E_T ⊣ Res_T` and
`adjS = E_S ⊣ Res_S` takes the inverse `(restrictionUpperStarIso a i).inv` to
`u = (derivedUpperStarExtendScalarsIso a i).hom`:
`mateEquiv_derivedUpperStarExtendScalarsIso_hom` identifies the mate of `u` with
`(restrictionUpperStarIso a i).inv` (after `restrictionUpperStarIso_eq`).
