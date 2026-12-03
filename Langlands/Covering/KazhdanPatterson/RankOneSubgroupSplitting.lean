import Langlands.Covering.KazhdanPatterson.SteinbergCoordinatePullback
import Langlands.Covering.BrylinskiDeligne.TypeARankOneSteinbergPresentationProof

/-! # Splitting a rank-one coordinate subgroup when its coroot defects vanish -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Covering.BrylinskiDeligne
open Matrix (SpecialLinearGroup)
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u v

variable {s : ℕ} {F : Type u} [Field F] {A : Type v} [CommGroup A]
  (f : Fin 2 ↪ Fin (s + 1))
  (σ : CentralTwoCocycle (SpecialLinearGroup (Fin (s + 1)) F) A)
  (n : ℕ) (hn : (n : F) ≠ 0) (hA : ∀ a : A, a ^ n = 1)

variable (hdefect : ∀ (α : TypeARoot 2) (x y : Fˣ),
  (rootCorootPowerDefect n (projection_surjective σ) hn σ.ker_projection_le_center
    (σ.ker_projection_pow n hA) (f.injective.ne α.property) x y).val = 1)

include hdefect in
private theorem ker_rankOneProjection_le_coordinateSteinbergHom :
    (typeASteinbergProjection 1 F).ker ≤ (coordinateSteinbergHom f σ n hn hA).ker := by
  have hTor : Function.Injective (typeATorusQuotientProjection 1 F) :=
    (typeARankOneSteinbergPresentation F).injective
  rw [typeASteinbergProjection_eq_comp, MonoidHom.ker_comp_of_injective _ _ hTor,
    SteinbergGroup.ker_toTorusDefectQuotient]
  apply Subgroup.normalClosure_le_normal
  intro z hz
  simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hz
  obtain ⟨α, x, y, rfl⟩ := hz
  change coordinateSteinbergHom f σ n hn hA (typeASteinbergDefect α x y).val = 1
  rw [coordinateSteinbergHom_torusDefect, hdefect]

/-- The canonical root lifts give a homomorphism from the embedded `SL₂`
when the coroot defects in that coordinate subgroup are trivial. -/
def rankOneCoordinateLift : SpecialLinearGroup (Fin 2) F →* σ.Extension :=
  (typeASteinbergProjection 1 F).liftOfSurjective (typeASteinbergProjection_surjective 1 F)
    ⟨coordinateSteinbergHom f σ n hn hA, ker_rankOneProjection_le_coordinateSteinbergHom f σ n hn hA hdefect⟩

theorem rankOneCoordinateLift_apply_projection (x : TypeASteinbergGroup 1 F) :
    rankOneCoordinateLift f σ n hn hA hdefect (typeASteinbergProjection 1 F x) =
      coordinateSteinbergHom f σ n hn hA x := by
  simp only [rankOneCoordinateLift, MonoidHom.liftOfRightInverse_comp_apply]

@[simp]
theorem projection_rankOneCoordinateLift (g : SpecialLinearGroup (Fin 2) F) :
    projection σ (rankOneCoordinateLift f σ n hn hA hdefect g) = slCoordinateEmbedding f g := by
  obtain ⟨x, rfl⟩ := typeASteinbergProjection_surjective 1 F g
  rw [rankOneCoordinateLift_apply_projection]
  exact coordinateSteinbergHom_right f σ n hn hA x

theorem rankOneCoordinateLift_transvection (α : TypeARoot 2) (t : F) :
    rankOneCoordinateLift f σ n hn hA hdefect (typeARootPoint α t) =
      typeARootPowerLift n (projection_surjective σ) (typeARootCoordinate f α) t := by
  rw [← typeASteinbergProjection_rootGenerator, rankOneCoordinateLift_apply_projection]
  exact coordinateSteinbergHom_rootGenerator f σ n hn hA α t

end Langlands.KazhdanPatterson
