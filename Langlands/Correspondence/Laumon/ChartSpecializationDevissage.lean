import Langlands.Correspondence.Laumon.NearbySpecializationProof
import WeilConjectures.TraceFormula.ConstructibleGeneration
import WeilConjectures.CategoryTheory.Adjunction.ProjectionMorphismDualizable

/-!
# Dévissage of specialization from the unit

On a strict chart with invertible specialization of the tensor unit, specialization is invertible
on pullbacks of complexes in the triangulated envelope of the dualizable objects.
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

open Functor.LaxMonoidal Functor.OplaxMonoidal

private theorem isIso_map_unit_app_of_dualizable {C D E : Type*}
    [Category* C] [Category* D] [Category* E] [MonoidalCategory C] [MonoidalCategory D]
    [MonoidalCategory E] [BraidedCategory C]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.Monoidal] (P : C ⥤ E) [P.Monoidal]
    [IsIso (P.map (adj.unit.app (𝟙_ C)))] {K : C} (hK : IsDualizable K) :
    IsIso (P.map (adj.unit.app K)) := by
  have hunit : (λ_ K).inv ≫ (adj.unit.app (𝟙_ C) ▷ K) ≫
      adj.projectionMorphism (F.obj (𝟙_ C)) K ≫
      G.map (μ F (𝟙_ C) K ≫ F.map (λ_ K).hom) = adj.unit.app K := by
    rw [← adj.homEquiv_id (𝟙_ C),
      ← reassoc_of% (adj.homEquiv_δ_whiskerRight (𝟙 (F.obj (𝟙_ C))) K)]
    rw [← adj.homEquiv_naturality_right, ← adj.homEquiv_naturality_left]
    simpa [← F.map_comp] using adj.homEquiv_id K
  have : IsIso (P.map (adj.unit.app (𝟙_ C) ▷ K)) := by
    have hi : IsIso (μ P (𝟙_ C) K ≫ P.map (adj.unit.app (𝟙_ C) ▷ K)) := by
      rw [← μ_natural_left]
      infer_instance
    exact IsIso.of_isIso_comp_left (μ P (𝟙_ C) K) _
  have := adj.isIso_projectionMorphism_of_isDualizable hK (F.obj (𝟙_ C))
  rw [← hunit, P.map_comp, P.map_comp, P.map_comp]
  infer_instance

private theorem isDualizable_obj_of_monoidal {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    {K : C} (hK : IsDualizable K) : IsDualizable (F.obj K) := by
  obtain ⟨_⟩ := hK
  exact ⟨@HasRightDual.mk _ _ _ _ _ (ExactPairing.map F K Kᘁ)⟩

private theorem isIso_map_unit_app_of_triangEnvelope {B C D E : Type*}
    [Category* B] [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [hC : BraidedCategory C]
    [HasZeroObject B] [Preadditive B] [HasShift B ℤ]
    [∀ (n : ℤ), (shiftFunctor B n).Additive] [Pretriangulated B]
    [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
    [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
    [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
    [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
    [HasZeroObject E] [Preadditive E] [HasShift E ℤ]
    [∀ (n : ℤ), (shiftFunctor E n).Additive] [Pretriangulated E]
    (F : B ⥤ C) [hFShift : F.CommShift ℤ] [F.IsTriangulated]
    {L : C ⥤ D} [hL : L.Monoidal] [L.CommShift ℤ] [L.IsTriangulated]
    {R : D ⥤ C} [R.CommShift ℤ] [R.IsTriangulated]
    (adj : L ⊣ R) [adj.CommShift ℤ]
    (P : C ⥤ E) [hP : P.Monoidal] [P.CommShift ℤ] [P.IsTriangulated]
    [IsIso (P.map (adj.unit.app (𝟙_ C)))] {K : B}
    (generators : ObjectProperty B) (hgen : ∀ W, generators W → IsDualizable (F.obj W))
    (hK : generators.triangEnvelope K) :
    IsIso (P.map (adj.unit.app (F.obj K))) := by
  let τ := Functor.whiskerLeft F (Functor.whiskerRight adj.unit P)
  exact τ.isIso_app_of_triangEnvelope
    (fun W hW ↦ isIso_map_unit_app_of_dualizable adj P (hgen W hW)) hK

set_option backward.isDefEq.respectTransparency false in
/-- If the tensor unit specializes isomorphically on a strict chart, so does the pullback of a
complex in the triangulated envelope of the dualizable bounded constructible complexes on a
separated finite-type scheme over a field of positive characteristic different from `ℓ`. -/
theorem isIso_chartSpecialization_of_triangEnvelope_isDualizable
    {k κ : Type u} [Field k] [Field κ] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k).Prime]
    [Fact (ringChar k ≠ ℓ)] {Y : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom]
    [QuasiCompact Y.hom] [IsSeparated Y.hom]
    {A : Type u} [CommRing A] {ι : A →+* endStrictRing κ} {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A)) (p : strictChart ι f ⟶ Y.left)
    (hunit : IsIso ((traitNearbyModel ι f).unit (Profinite.padicAlgClRingObj ℓ)))
    (K : Dᵇc(Y.left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hK : ObjectProperty.triangEnvelope IsDualizable K) :
    IsIso (chartSpecialization (Profinite.padicAlgClRingObj ℓ) f
      (L((p)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj K.obj)) := by
  let Λ := Profinite.padicAlgClRingObj ℓ
  let M := traitNearbyModel ι f
  have : IsNoetherian Y.left := isNoetherian_of_locallyOfFiniteType Y.hom
  let BC := boundedConstructible (condensedRingObj Λ Y.left)
  let I := BC.ι
  let Q := L((p)^*⟦Λ⟧)
  let _ : BC.IsMonoidal := isMonoidal_boundedConstructible ℓ Y
  let _ : I.Monoidal := ObjectProperty.monoidalι BC
  let _ : Q.Monoidal := monoidal_leftDerivedUpperStar Λ p
  let _ : I.CommShift ℤ := inferInstanceAs (BC.ι.CommShift ℤ)
  let _ : Q.CommShift ℤ := inferInstanceAs (L((p)^*⟦Λ⟧).CommShift ℤ)
  have : I.IsTriangulated := inferInstanceAs BC.ι.IsTriangulated
  have : Q.IsTriangulated := inferInstanceAs L((p)^*⟦Λ⟧).IsTriangulated
  have hη : IsIso (L((M.i)^*⟦Λ⟧).map
      ((derivedUpperStarLowerStarAdjunction Λ M.j).unit.app (𝟙_ _))) := by
    rw [chartSpecialization_unit, chartSpecialization_eq] at hunit
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ (leftDerivedUpperStarUnitIso Λ M.i).inv
      (L((M.i)^*⟦Λ⟧).map ((derivedUpperStarLowerStarAdjunction Λ M.j).unit.app (𝟙_ _)))
      inferInstance hunit
  rw [chartSpecialization_eq]
  exact isIso_map_unit_app_of_triangEnvelope
    (hC := DerivedCategory.braidedCategory' (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology M.total) Ab.{u + 1}) (condensedRingObj Λ M.total)))
    (hFShift := Functor.CommShift.comp I Q)
    (hL := monoidal_leftDerivedUpperStar Λ M.j)
    (hP := monoidal_leftDerivedUpperStar Λ M.i)
    (I ⋙ Q)
    (derivedUpperStarLowerStarAdjunction Λ M.j) L((M.i)^*⟦Λ⟧) IsDualizable
    (fun _ hW ↦ isDualizable_obj_of_monoidal Q (isDualizable_obj_of_monoidal I hW)) hK

end Langlands.Henniart.Laumon
