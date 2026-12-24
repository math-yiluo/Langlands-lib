import Langlands.Stabilization.Ordinary.Spectral.InvariantInduction

/-! Support under successive transfers in the invariant recursion. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500

open scoped Classical NNReal
open Langlands.Endoscopy.Global

namespace Langlands.Stabilization.Ordinary.Spectral.InvariantInduction.Diagram

universe w u v z
variable {F : Type} [Field F] [NumberField F] {ι : Type z} (A : Diagram.{w,u,v,z} F ι)

/-- Keep the total shift along a chain of proper transfers of a test. -/
inductive Image : ∀ i, ℝ≥0 → (A.site i).Test → Prop
  | start (i : ι) (x : (A.site i).Test) : Image i 0 x
  | step {i : ι} {δ : ℝ≥0} {x : (A.site i).Test} (c : (A.site i).Proper)
      (h : Image i δ x) :
      Image (A.next i c) (δ + (A.link i c).shift) ((A.link i c).representative x)

/-- Only ordinary evaluations on images of tests are constrained at positive shifts. -/
def Supported : Prop :=
  ∀ {i δ x}, A.Image i δ x → ∀ t : ℝ, t < δ → (A.site i).formulas.atRadius t x = 0

/-- A stronger criterion in terms of supports of the ordinary spectra. -/
structure Bounds where
  lower : ι → ℝ≥0
  support : ∀ i, (A.site i).formulas.radii ⊆ Set.Ici (lower i : ℝ)
  grows : ∀ i c, lower i + (A.link i c).shift ≤ lower (A.next i c)

variable {A}

theorem Bounds.le (B : A.Bounds) {i δ x} (h : A.Image i δ x) : δ ≤ B.lower i := by
  induction h with
  | start => exact zero_le
  | @step i δ x c _ ih => exact (add_le_add_left ih _).trans (B.grows i c)

theorem Bounds.supported (B : A.Bounds) : A.Supported := by
  intro i δ x h t ht
  have hlt : t < (B.lower i : ℝ) := ht.trans_le (NNReal.coe_le_coe.mpr (B.le h))
  rw [(A.site i).formulas.atRadius_zero (fun hm => hlt.not_ge (B.support i hm))]
  rfl

theorem supported_of_zero (h : ∀ i c, (A.link i c).shift = 0) : A.Supported :=
  Bounds.supported (A := A) {
    lower := fun _ => 0
    support := fun i => (A.site i).formulas.radii_nonneg
    grows := fun i c => by simp [h i c] }

namespace Supported

variable (H : A.Supported)
include H

theorem residual_zero {i δ x} (h : A.Image i δ x) (t : ℝ) (ht : t < δ) :
    A.residual i (some t) x = 0 := by
  induction i using (measure A.rank).wf.induction generalizing δ t with
  | h i ih =>
    rw [A.residual_eq, LinearMap.sub_apply, ordinary, H h t ht, A.proper_apply]
    refine sub_eq_zero.mpr (Finset.sum_eq_zero fun c _ => ?_).symm
    exact mul_eq_zero_of_right _ (ih (A.next i c) (A.decrease i c) (.step c h)
      (t + ((A.link i c).shift : ℝ)) (by rw [NNReal.coe_add]; gcongr))

theorem correction_zero (i : ι) (x : (A.site i).Test) : A.correction i x = 0 := by
  unfold correction
  refine Finset.sum_eq_zero fun c _ => mul_eq_zero_of_right _ ?_
  refine (tsum_congr (g := fun _ => (0 : ℂ)) fun t => ?_).trans tsum_zero
  exact H.residual_zero (.step c (.start i x)) t.val (by rw [zero_add]; exact t.property)

theorem hasSum_proper (i : ι) (x : (A.site i).Test) :
    HasSum (fun t : ℝ≥0 => A.proper i (some t.val) x) (A.proper i none x) := by
  simpa only [H.correction_zero, sub_zero] using A.hasSum_proper_sub i x

theorem hasSum_stable (i : ι) (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit)
    (x : (A.site i).Test) :
    HasSum (fun t : ℝ≥0 => A.stable i hq (some t.val) x) (A.stable i hq none x) :=
  (A.hasSum_stable_iff i hq x).mpr (H.correction_zero i x)

theorem hasSum_endoscopic (i : ι) (x : (A.site i).Test) :
    HasSum (fun t : ℝ≥0 => A.endoscopic i (some t.val) x) (A.endoscopic i none x) :=
  (A.hasSum_endoscopic_iff i x).mpr (.inr (H.correction_zero i x))

theorem full_stable (i : ι) (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit)
    (hs : ∀ t : ℝ≥0, (A.site i).model.unstable ≤ LinearMap.ker (A.stable i hq (some t.val))) :
    (A.site i).model.unstable ≤ LinearMap.ker (A.stable i hq none) := by
  intro x hx
  exact (H.hasSum_stable i hq x).unique
    (hasSum_zero.congr_fun fun t => LinearMap.mem_ker.mp (hs t hx))

theorem full_eq (i : ι) (he : ∀ t : ℝ≥0, A.endoscopic i (some t.val) = A.ordinary i (some t.val)) :
    A.endoscopic i none = A.ordinary i none := by
  ext x
  exact (H.hasSum_endoscopic i x).unique
    (((A.site i).formulas.hasSum_nonneg x).congr_fun fun t => DFunLike.congr_fun (he t) x)

end Supported
end Langlands.Stabilization.Ordinary.Spectral.InvariantInduction.Diagram
