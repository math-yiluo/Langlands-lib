import Langlands.Correspondence.Laumon.ChartSpecializationRestriction
import WeilConjectures.TraceFormula.Specialization.NearbyCyclesTateTwist
import WeilConjectures.TraceFormula.Specialization.NearbyCyclesZeroTwist

/-!
# Specialization maps and twists by dualizable complexes

For a nearby-cycles model `M` (`NearbyCyclesModel` of the Weil conjectures package), the
specialization map `Li^* W ⟶ Ψ(T)` attached to an identification `e : Lε^* T ≅ Lj^* W` is
`Li^*` of the unit of the adjunction `Lj^* ⊣ Rj_*` followed by `Rj_* e⁻¹`. Whether it is an
isomorphism does not depend on `e` (`isIso_twistSpecializationMap_iff`). The specialization map of
a tensor product of two identifications is the tensor product of the two specialization maps,
up to the lax tensor maps of `Li^*` and of the nearby cycles
(`tensorMap_twistSpecializationMap`). With the invertibility of the twist by a dualizable
complex (`NearbyCyclesModel.isIso_whiskerLeft_twistSpecializationMap_comp_tensorMap`), this
shows that tensoring with a dualizable complex and shifting preserve the invertibility of the
specialization map. The last section applies this to the specialization maps
`chartSpecialization` of strict charts.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Abstract

variable {B C D S : Type*} [Category B] [Category C] [Category D] [Category S]
  {F : D ⥤ C} {G : C ⥤ D} (adj : F ⊣ G) (E : B ⥤ C) (I : D ⥤ S)

/-- Changing the isomorphism `e : E T ≅ F W` composes `I` of the unit of `F ⊣ G` followed by
`G e⁻¹` with an automorphism of `I G E T`. -/
theorem map_unit_comp_map_inv_eq_comp {W : D} {T : B} (e₁ e₂ : E.obj T ≅ F.obj W) :
    I.map (adj.unit.app W ≫ G.map e₂.inv) =
      I.map (adj.unit.app W ≫ G.map e₁.inv) ≫ I.map (G.map (e₁.hom ≫ e₂.inv)) := by
  rw [← I.map_comp, Category.assoc, ← G.map_comp, Iso.inv_hom_id_assoc]

/-- Whether `I` of the unit of `F ⊣ G` followed by `G e⁻¹` is an isomorphism does not depend on
the isomorphism `e : E T ≅ F W`. -/
theorem isIso_map_unit_comp_map_inv_iff {W : D} {T : B} (e₁ e₂ : E.obj T ≅ F.obj W) :
    IsIso (I.map (adj.unit.app W ≫ G.map e₁.inv)) ↔
      IsIso (I.map (adj.unit.app W ≫ G.map e₂.inv)) := by
  rw [map_unit_comp_map_inv_eq_comp adj E I e₁ e₂]
  have : IsIso (I.map (G.map (e₁ ≪≫ e₂.symm).hom)) := inferInstance
  exact (isIso_comp_right_iff _ _).symm

variable [MonoidalCategory B] [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory S]
  [F.Monoidal] [E.Monoidal]

/-- For the tensor product of two isomorphisms `eA : E A ≅ F WA` and `eB : E A' ≅ F WB`, the unit
of `F ⊣ G` followed by `G` of the inverse is the tensor product of the corresponding maps for `eA`
and `eB`, followed by the lax tensor map of `G` (the transpose of the tensor product of the
counits) and `G` of the tensor map of `E`. -/
theorem unit_comp_map_tensorIso_inv {WA WB : D} {A A' : B} (eA : E.obj A ≅ F.obj WA)
    (eB : E.obj A' ≅ F.obj WB) :
    adj.unit.app (WA ⊗ WB) ≫ G.map ((Functor.Monoidal.μIso E A A').symm ≪≫ (eA ⊗ᵢ eB) ≪≫
        Functor.Monoidal.μIso F WA WB).inv =
      ((adj.unit.app WA ≫ G.map eA.inv) ⊗ₘ (adj.unit.app WB ≫ G.map eB.inv)) ≫
        adj.homEquiv _ _ (Functor.OplaxMonoidal.δ F _ _ ≫
          (adj.counit.app (E.obj A) ⊗ₘ adj.counit.app (E.obj A'))) ≫
          G.map (Functor.LaxMonoidal.μ E A A') := by
  have hu : ∀ {W : D} {T : B} (e : E.obj T ≅ F.obj W),
      adj.unit.app W ≫ G.map e.inv = adj.homEquiv _ _ e.inv := fun e ↦
    (adj.homEquiv_unit (f := e.inv)).symm
  have ha : F.map (adj.homEquiv _ _ eA.inv) ≫ adj.counit.app (E.obj A) = eA.inv :=
    (adj.homEquiv_counit (g := _)).symm.trans ((adj.homEquiv _ _).symm_apply_apply _)
  have hb : F.map (adj.homEquiv _ _ eB.inv) ≫ adj.counit.app (E.obj A') = eB.inv :=
    (adj.homEquiv_counit (g := _)).symm.trans ((adj.homEquiv _ _).symm_apply_apply _)
  rw [hu, hu, hu, ← Adjunction.homEquiv_naturality_right, ← Adjunction.homEquiv_naturality_left]
  congr 1
  rw [Category.assoc, ← Functor.OplaxMonoidal.δ_natural_assoc, tensorHom_comp_tensorHom_assoc]
  simp only [ha, hb, Iso.trans_inv, Iso.symm_inv, tensorIso_inv, Functor.Monoidal.μIso_inv,
    Functor.Monoidal.μIso_hom, Category.assoc]
  rfl

variable [I.LaxMonoidal]

/-- The maps `I` of the unit of `F ⊣ G` followed by `G e⁻¹` are compatible with the tensor
products: for the tensor product `e` of `eA` and `eB`, the lax tensor map of `I` followed by the
map of `e` is the tensor product of the maps of `eA` and `eB`, followed by the lax tensor map of
`I G E`. -/
theorem μ_comp_map_unit_comp_map_tensorIso_inv {WA WB : D} {A A' : B}
    (eA : E.obj A ≅ F.obj WA) (eB : E.obj A' ≅ F.obj WB) :
    Functor.LaxMonoidal.μ I WA WB ≫
        I.map (adj.unit.app (WA ⊗ WB) ≫ G.map ((Functor.Monoidal.μIso E A A').symm ≪≫
          (eA ⊗ᵢ eB) ≪≫ Functor.Monoidal.μIso F WA WB).inv) =
      (I.map (adj.unit.app WA ≫ G.map eA.inv) ⊗ₘ I.map (adj.unit.app WB ≫ G.map eB.inv)) ≫
        Functor.LaxMonoidal.μ I _ _ ≫
          I.map (adj.homEquiv _ _ (Functor.OplaxMonoidal.δ F _ _ ≫
            (adj.counit.app (E.obj A) ⊗ₘ adj.counit.app (E.obj A'))) ≫
              G.map (Functor.LaxMonoidal.μ E A A')) := by
  rw [unit_comp_map_tensorIso_inv adj E eA eB, Functor.LaxMonoidal.μ_natural_assoc]
  simp only [Functor.map_comp]
  rfl

end Abstract

section Model

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {X X' : Scheme.{u}} (M : NearbyCyclesModel X X')

/-- Whether a specialization map is an isomorphism does not depend on the identification `e`. -/
theorem isIso_twistSpecializationMap_iff
    {W : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology M.total) Ab.{u + 1})
      (condensedRingObj Λ M.total))}
    {T : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))}
    (e₁ e₂ : L((M.ε)^*⟦Λ⟧).obj T ≅ L((M.j)^*⟦Λ⟧).obj W) :
    IsIso (M.twistSpecializationMap Λ e₁) ↔ IsIso (M.twistSpecializationMap Λ e₂) :=
  isIso_map_unit_comp_map_inv_iff (derivedUpperStarLowerStarAdjunction Λ M.j) L((M.ε)^*⟦Λ⟧)
    L((M.i)^*⟦Λ⟧) e₁ e₂

/-- The specialization maps are compatible with the tensor products: for the tensor product of
two identifications, the lax tensor map of `Li^*` followed by the specialization map of the tensor
product is the tensor product of the specialization maps followed by the lax tensor map of the
nearby cycles. -/
theorem tensorMap_twistSpecializationMap
    {WA WB : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology M.total)
      Ab.{u + 1}) (condensedRingObj Λ M.total))}
    {A B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))}
    (eA : L((M.ε)^*⟦Λ⟧).obj A ≅ L((M.j)^*⟦Λ⟧).obj WA)
    (eB : L((M.ε)^*⟦Λ⟧).obj B ≅ L((M.j)^*⟦Λ⟧).obj WB) :
    Functor.LaxMonoidal.μ L((M.i)^*⟦Λ⟧) WA WB ≫
        M.twistSpecializationMap Λ ((Functor.Monoidal.μIso L((M.ε)^*⟦Λ⟧) A B).symm ≪≫
          (eA ⊗ᵢ eB) ≪≫ Functor.Monoidal.μIso L((M.j)^*⟦Λ⟧) WA WB) =
      (M.twistSpecializationMap Λ eA ⊗ₘ M.twistSpecializationMap Λ eB) ≫
        M.tensorMap Λ A B :=
  μ_comp_map_unit_comp_map_tensorIso_inv (derivedUpperStarLowerStarAdjunction Λ M.j)
    L((M.ε)^*⟦Λ⟧) L((M.i)^*⟦Λ⟧) eA eB

attribute [local instance] DerivedCategory.braidedCategory' in
/-- If the specialization map of `A` is an isomorphism and `WB` is dualizable, then the
specialization map of `A ⊗ B` is an isomorphism, for every identification of `Lε^*(A ⊗ B)` with
`Lj^*(WA ⊗ WB)`. -/
theorem isIso_twistSpecializationMap_tensor
    {WA WB : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology M.total)
      Ab.{u + 1}) (condensedRingObj Λ M.total))}
    {A B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))}
    (eA : L((M.ε)^*⟦Λ⟧).obj A ≅ L((M.j)^*⟦Λ⟧).obj WA)
    (eB : L((M.ε)^*⟦Λ⟧).obj B ≅ L((M.j)^*⟦Λ⟧).obj WB)
    (hA : IsIso (M.twistSpecializationMap Λ eA)) (hB : IsDualizable WB)
    (e : L((M.ε)^*⟦Λ⟧).obj (A ⊗ B) ≅ L((M.j)^*⟦Λ⟧).obj (WA ⊗ WB)) :
    IsIso (M.twistSpecializationMap Λ e) := by
  rw [isIso_twistSpecializationMap_iff Λ M e ((Functor.Monoidal.μIso L((M.ε)^*⟦Λ⟧) A B).symm ≪≫
    (eA ⊗ᵢ eB) ≪≫ Functor.Monoidal.μIso L((M.j)^*⟦Λ⟧) WA WB),
    ← isIso_comp_left_iff (Functor.LaxMonoidal.μ L((M.i)^*⟦Λ⟧) WA WB),
    tensorMap_twistSpecializationMap, MonoidalCategory.tensorHom_def, Category.assoc]
  have := M.isIso_whiskerLeft_twistSpecializationMap_comp_tensorMap Λ hB eB A
  infer_instance

/-- If the specialization map of `e : Lε^* T ≅ Lj^* W` is an isomorphism, then so is the
specialization map of every identification of `Lε^*(T[n])` with `Lj^*(W[n])`. -/
theorem isIso_twistSpecializationMap_shift
    {W : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology M.total) Ab.{u + 1})
      (condensedRingObj Λ M.total))}
    {T : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))}
    (e : L((M.ε)^*⟦Λ⟧).obj T ≅ L((M.j)^*⟦Λ⟧).obj W) (h : IsIso (M.twistSpecializationMap Λ e))
    (n : ℤ) (e' : L((M.ε)^*⟦Λ⟧).obj (T⟦n⟧) ≅ L((M.j)^*⟦Λ⟧).obj (W⟦n⟧)) :
    IsIso (M.twistSpecializationMap Λ e') := by
  rw [isIso_twistSpecializationMap_iff Λ M e' (((L((M.ε)^*⟦Λ⟧).commShiftIso n).app T) ≪≫
    (shiftFunctor _ n).mapIso e ≪≫ ((L((M.j)^*⟦Λ⟧).commShiftIso n).app W).symm)]
  have hs : IsIso ((shiftFunctor _ n).map (M.twistSpecializationMap Λ e)) := inferInstance
  rw [← NearbyCyclesModel.twistSpecializationMap_shift_comp Λ e n] at hs
  exact (isIso_comp_right_iff _ _).1 ((isIso_comp_left_iff _ _).1 hs)

end Model

section Chart

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
  {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

/-- On a strict chart, if the specialization map of `K₁` is an isomorphism and `K₂` is
dualizable, then the specialization map of `K₁ ⊗ K₂` is an isomorphism. -/
theorem isIso_chartSpecialization_tensor
    {K₁ K₂ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))}
    (h₁ : IsIso (chartSpecialization Λ f K₁)) (h₂ : IsDualizable K₂) :
    IsIso (chartSpecialization Λ f (K₁ ⊗ K₂)) := by
  let M := traitNearbyModel ι f
  have h : M.j ≫ 𝟙 (strictChart ι f) = M.ε := Category.comp_id M.j
  let e : ∀ K, L((M.ε)^*⟦Λ⟧).obj K ≅ L((M.j)^*⟦Λ⟧).obj K := fun K ↦
    (leftDerivedUpperStarCompOfEq Λ h).app K ≪≫
      L((M.j)^*⟦Λ⟧).mapIso ((leftDerivedUpperStarId Λ (strictChart ι f)).app K)
  exact isIso_twistSpecializationMap_tensor Λ M (e K₁) (e K₂) h₁ h₂ (e (K₁ ⊗ K₂))

/-- On a strict chart, if the specialization map of `K` is an isomorphism, then so is the
specialization map of every shift of `K`. -/
theorem isIso_chartSpecialization_shift
    {K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))}
    (hK : IsIso (chartSpecialization Λ f K)) (n : ℤ) :
    IsIso (chartSpecialization Λ f (K⟦n⟧)) := by
  let M := traitNearbyModel ι f
  have h : M.j ≫ 𝟙 (strictChart ι f) = M.ε := Category.comp_id M.j
  let e : ∀ K, L((M.ε)^*⟦Λ⟧).obj K ≅ L((M.j)^*⟦Λ⟧).obj K := fun K ↦
    (leftDerivedUpperStarCompOfEq Λ h).app K ≪≫
      L((M.j)^*⟦Λ⟧).mapIso ((leftDerivedUpperStarId Λ (strictChart ι f)).app K)
  exact isIso_twistSpecializationMap_shift Λ M (e K) hK n (e (K⟦n⟧))

end Chart

end Langlands.Henniart.Laumon
