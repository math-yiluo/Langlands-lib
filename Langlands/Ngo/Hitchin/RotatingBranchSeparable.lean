import Langlands.Ngo.Hitchin.PointedSmoothLocusProof
import Langlands.Ngo.Hitchin.DiscBranch
import Mathlib.RingTheory.Etale.Field

/-! # Separability of a branch over a generically étale cover -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped nonZeroDivisors

namespace Langlands.Ngo.Hitchin.Branch
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {k F : Type u} [Field k] [Field F]
local notation "R" => PowerSeries k
local notation "K" => LaurentSeries k
variable [Algebra (LaurentSeries k) F] [Algebra (PowerSeries k) F]
  [IsScalarTower (PowerSeries k) (LaurentSeries k) F] [FiniteDimensional (LaurentSeries k) F]
local notation "A" => integralClosure (PowerSeries k) F

theorem generic_square :
    IsPullback (Spec.algebraMap K F) (Spec.algebraMap A F)
      (Spec.algebraMap R K) (Spec.algebraMap R A) := by
  have : IsLocalization (Algebra.algebraMapSubmonoid A R⁰) F :=
    IsIntegralClosure.isLocalization R K F A
  have : Algebra.IsPushout R A K F := Algebra.isPushout_of_isLocalization R⁰ K A F
  exact (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout R A K F)).flip

private theorem etale_of_open {Y P S B T : Scheme.{u}} {i : Y ⟶ P} [IsOpenImmersion i]
    {π : P ⟶ S} {t : T ⟶ S} {b : B ⟶ Y} {l : B ⟶ T}
    (sq : IsPullback l b t (i ≫ π)) (he : Etale (pullback.fst t π)) :
    Etale l := by
  let f := pullback.lift l (b ≫ i) (by rw [sq.w, Category.assoc])
  have h : IsPullback f b (pullback.snd t π) i :=
    IsPullback.of_right (by rw [show f ≫ _ = l from pullback.lift_fst _ _ _]; exact sq)
      (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback t π)
  have : IsOpenImmersion f := MorphismProperty.of_isPullback h.flip inferInstance
  rw [← show f ≫ pullback.fst t π = l from pullback.lift_fst _ _ _]
  infer_instance

theorem separable {X Z : Scheme.{u}} (p : Z ⟶ X) (U : X.Opens) [Etale (p ∣_ U)]
    (d : Spec (.of R) ⟶ X) (hu : Set.range (Spec.algebraMap R K ≫ d) ⊆ (U : Set X))
    (i : Spec (.of A) ⟶ pullback d p) [IsOpenImmersion i]
    (hi : i ≫ pullback.fst d p = Spec.algebraMap R A) :
    Algebra.IsSeparable K F := by
  have sq := generic_square (k := k) (F := F)
  rw [← hi] at sq
  have he := PointedSmoothLocus.etale_of_range
    (((IsPullback.of_hasPullback (Spec.algebraMap R K) (pullback.fst d p)).flip).paste_horiz
      (IsPullback.of_hasPullback d p).flip) U hu
  have : Algebra.Etale K F := RingHom.etale_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mp (etale_of_open sq he))
  exact Algebra.FormallyUnramified.isSeparable K F

end Langlands.Ngo.Hitchin.Branch
