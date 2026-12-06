# The unit law of the twists of the cone triangles of specialization on a strict chart

Let `f : X ⟶ Spec A` be a chart over `Spec A`, with a chosen ring map
`ι : A →+* endStrictRing k`, and strict chart `T`. In the nearby-cycles model
`traitNearbyModel`, `i` is the inclusion of the special fibre and `j` is the
map from the geometric generic fibre to the strict chart through the generic
fibre. Module `Langlands.Correspondence.Laumon.ChartConeTensor`
gives the tensor comparison of the cone triangles of specialization,
`chartConeTensorHom : T(K) ⊗ Li^* W ⟶ T(K ⊗ W)`.

* `chartConeTensorHom_unit_hom₃ K`: the third component of
  `chartConeTensorHom` at `(K, 𝟙)`, followed by the map of cone triangles of
  the right unitor of `K`, is `T(K)₃ ◁ ε⁻¹` followed by the right unitor.
  Here `ε : 𝟙 ≅ Li^* 𝟙` is the unit comparison of the strong monoidal
  derived pullback `Li^*` (`Functor.Monoidal.εIso`).

The Library uses this unit law for the twists of vanishing cycles followed by
trivializations (module
`Langlands.Correspondence.Laumon.VanishingBaseLineTrivialization`).

The module's header states the instance conventions. They are those of
`Langlands.Correspondence.Laumon.ChartConeTensor`.

## Proof

`chartConeTensorHom` is `unitConeTensorHom` for the adjunction `j^* ⊣ j_*`
and the counit of the derived pullback `Li^*`. The claim is
`DerivedTensorCone.unitConeTensorHom_unit_hom₃_of_eq` (module
`Langlands.CategoryTheory.DerivedUnitConeTensorUnit`). Its hypothesis says
that `ε⁻¹` is `αi(π𝒜 𝟙) ≫ Qh(π𝒮(ε_i⁻¹))`: the counit of `Li^*` at the unit
complex followed by the image under `Qh` of the class `π𝒮(ε_i⁻¹)` of the
inverse unit comparison `ε_i⁻¹` of `i^*` on complexes, where `π𝒜` and `π𝒮`
are the quotient functors from complexes to the homotopy categories. It is
checked as follows:

* `ε⁻¹` of `i^*` on complexes is the counit `η`
  (`Functor.Monoidal.inv_ε`). In weil-conjectures, `η` is the inverse of
  `mapCochainComplexεIso` (`Functor.mapCochainComplex_η`). That isomorphism
  is the unit comparison of `i^*` in degree `0`, composed with the
  commutation of `i^*` with complexes in one degree.
* `ε⁻¹` of `Li^*` is by definition `CondensedRing.leftDerivedUpperStarUnitIso`
  of weil-conjectures. Its morphism `Li^* 𝟙 ⟶ 𝟙` is the counit at the unit,
  followed by `Qh` of the composite of three maps of the homotopy category:
  the component of `mapHomotopyCategoryFactors` at the unit complex (whose
  morphism is the identity), and the classes under the quotient functor of the
  commutation of `i^*` with complexes in one degree and of the inverse unit
  comparison of `i^*` in degree `0`.
* After unfolding both sides with `simp only`, they agree by
  `DerivedTensorCone.trans_mapIso_trans_hom_of_hom_eq_id`, applied by
  `exact`. Rewriting does not apply here, because the two sides state the
  unit object with different but definitionally equal monoidal structures.
