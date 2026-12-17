import Langlands.Ngo.Counting.GeometricCompact
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.TopologicalInvariance
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperStarUnitCoherence

/-! # Finiteness and proper pullback for geometric compact supports -/

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Counting

universe u

section Pullback

variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K] [Fact (ringChar K).Prime]
  [Fact (ringChar K ≠ ℓ)] {X Y Z : Over (Spec (.of K))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]

variable (X) in
lemma compactUnitMap_id : compactUnitMap ℓ (𝟙 X) = 𝟙 _ := by
  unfold compactUnitMap compactUnit
  rw [compactPullback_id_app, ← boundedConstructibleUpperStarId_hom_app_unit,
    ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  rfl

lemma compactUnitMap_comp (g : Z ⟶ Y) (h : Y ⟶ X) [IsProper g.left] [IsProper h.left] :
    compactUnitMap ℓ (g ≫ h) = compactUnitMap ℓ h ≫ compactUnitMap ℓ g := by
  unfold compactUnitMap compactUnit
  rw [compactPullback_comp_app, ← boundedConstructibleUpperStarComp_hom_app_unit ℓ g h]
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app_assoc]
  rw [Functor.map_comp, compactPullback_naturality_assoc]

lemma isIso_compactUnitMap (h : Y ⟶ X) [IsProper h.left] [IsFinite h.left]
    [IsUniversalHomeomorphism h.left] : IsIso (compactUnitMap ℓ h) := by
  have := isIso_unit_boundedConstructibleUpperStarLowerStarAdjunction ℓ h
  unfold compactUnitMap compactUnit
  rw [compactPullback_app]
  infer_instance

end Pullback

/-- Geometric compact supports have finite dimension and finite degree support.
Proper pullback is contravariantly functorial and inverts finite universal homeomorphisms. -/
theorem geometricCompact : GeometricCompactStatement.{u} := by
  intro ℓ _ K _ _ _ _ X _ _ _
  let I := (boundedConstructible
    (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (point K).left)).ι
  let D : ShiftDecomposition (𝟙_ _) (compactUnit ℓ X).obj :=
    (nonempty_shiftDecomposition_point ℓ K (compactUnit ℓ X)).some.map I
  refine ⟨fun i ↦ D.finiteDimensional_obj (gradedHom ℓ K (-i)), ?_, ?_, ?_⟩
  · refine ⟨Finset.univ.image (fun j ↦ -D.deg j), fun i hi ↦ ?_⟩
    apply D.subsingleton_obj (gradedHom ℓ K (-i))
    intro j
    apply subsingleton_hom_shiftedUnit ℓ K (-i) (D.deg j)
    exact fun e ↦ hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by rw [← e, neg_neg]⟩)
  · intro i
    unfold compactMap compactGroup
    rw [compactUnitMap_id, ObjectProperty.FullSubcategory.id_hom,
      CategoryTheory.Functor.map_id, ModuleCat.hom_id]
  · intro Y _ _ _ h _
    constructor
    · intro hf hu i
      have := isIso_compactUnitMap ℓ h
      exact ((I ⋙ gradedHom ℓ K (-i)).mapIso (asIso (compactUnitMap ℓ h))).toLinearEquiv.bijective
    · intro Z _ _ _ g _ i
      unfold compactMap compactGroup
      rw [compactUnitMap_comp, ObjectProperty.FullSubcategory.comp_hom,
        Functor.map_comp, ModuleCat.hom_comp]

end Langlands.Ngo.Counting
