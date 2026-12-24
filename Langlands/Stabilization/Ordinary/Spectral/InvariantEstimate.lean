import Langlands.Stabilization.Ordinary.Spectral.InvariantSupport
import Langlands.Stabilization.Ordinary.Spectral.MultiplierShift

/-! Matching and multiplier convergence in the invariant recursion. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500

open scoped Classical NNReal
open Langlands.Endoscopy.Global

namespace Langlands.Stabilization.Ordinary.Spectral.InvariantInduction

open Multiplier
universe w u v z
variable {F : Type} [Field F] [NumberField F] {ι : Type z}

namespace Link

variable {X Y : Site.{w,u,v} F} {c : X.Proper} (E : Link X c Y)

/-- Images of matching tensors in the two fixed level spaces. -/
def Matches (x : X.Test) (y : Y.Test) : Prop :=
  ∃ f g, E.source.atLevel f = x ∧ E.target.atLevel g = y ∧
    IsTransferAt E.transfer X.level.V f g

theorem matches_representative (x : X.Test) : E.Matches x (E.representative x) :=
  ⟨E.lift x, E.tensor x, E.lift_spec x, rfl, E.tensor_spec x⟩

theorem Matches.apply {E : Link X c Y} {x : X.Test} {y : Y.Test} (h : E.Matches x y)
    (R : E.Rows) {s : Y.Test →ₗ[ℂ] ℂ} (hs : Y.model.unstable ≤ LinearMap.ker s) :
    s (E.representative x) = s y := by
  obtain ⟨f, g, rfl, rfl, hm⟩ := h
  exact E.eval_match R s hs hm

end Link

namespace Diagram

variable (A : Diagram.{w,u,v,z} F ι)

theorem endoscopic_match (i : ι) (r : Option ℝ) (x : (A.site i).Test)
    (R : ∀ c, (A.link i c).Rows)
    (hs : ∀ c, (A.site (A.next i c)).model.unstable ≤
      LinearMap.ker (A.residual (A.next i c) (A.move i c r)))
    (y : ∀ c, (A.site (A.next i c)).Test) (hy : ∀ c, (A.link i c).Matches x (y c)) :
    A.endoscopic i r x =
      (∑ c ∈ (A.site i).classes A.finite, (A.site i).weight c *
        A.stable (A.next i c) (A.link i c).target_quasi (A.move i c r) (y c)) +
      if (A.site i).S.G.toMultipleGroup.IsQuasiSplit then A.residual i r x else 0 := by
  rw [endoscopic, LinearMap.add_apply, A.proper_apply]
  congr 1
  · exact Finset.sum_congr rfl fun c _ => congrArg ((A.site i).weight c * ·)
      ((hy c).apply (R c) (hs c))
  · split <;> rfl

variable {V W : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  [∀ i, Group (W i)] [∀ i, FiniteDimensional ℝ (V i)] [∀ i, MeasurableSpace (V i)]
  [∀ i, BorelSpace (V i)] (ρ : ∀ i, W i →* V i ≃ₗᵢ[ℝ] V i)
  (M : ∀ i, (V i → ℂ) → Module.End ℂ (A.site i).Test)

/-- The multiplier action must carry a chosen matching pair to a matching
pair. Only the images in the two projected test spaces are prescribed. -/
structure Compatible where
  rows : ∀ i c, (A.link i c).Rows
  lower : ∀ i c, ∀ t : ℝ, 0 ≤ t → (A.site (A.next i c)).model.unstable ≤
    LinearMap.ker (A.residual (A.next i c) (some t))
  shift : ∀ i c, Shift (ρ i) (ρ (A.next i c))
  radius : ∀ i c, ((A.link i c).shift : ℝ) = (shift i c).radius
  matching : ∀ i c (x : (A.site i).Test) (N : ℝ), 0 < N → ∀ g, BoundedTest (ρ i) N g →
    (A.link i c).Matches (M i g x)
      (M (A.next i c) ((shift i c).push g) ((A.link i c).representative x))

/-- The estimate on the given ordinary invariant spectral forms. -/
def OrdinaryEstimate : Prop :=
  ∀ i (x : (A.site i).Test), Estimate (ρ i) (fun t g => (A.site i).formulas.atRadius t (M i g x))

variable {A ρ M}

namespace Compatible

variable (H : A.Compatible ρ M)
include H

theorem proper (i : ι) (x : (A.site i).Test)
    (ih : ∀ c (y : (A.site (A.next i c)).Test), Estimate (ρ (A.next i c))
      (fun t g => A.residual (A.next i c) (some t) (M (A.next i c) g y))) :
    Estimate (ρ i) (fun t g => A.proper i (some t) (M i g x)) := by
  simp only [A.proper_apply]
  refine Estimate.sum _ (fun c t g => (A.site i).weight c *
    A.residual (A.next i c) (A.move i c (some t)) ((A.link i c).representative (M i g x)))
    fun c _ => Estimate.scale ?_ _
  apply (H.shift i c).estimate (ih c ((A.link i c).representative x))
  intro N hN g hg t ht
  have hs := H.lower i c _ (add_nonneg ht (H.shift i c).nonneg)
  simp only [move, Option.map_some, H.radius]
  exact (H.matching i c x N hN g hg).apply (H.rows i c) hs

theorem residual (ho : A.OrdinaryEstimate ρ M) (i : ι) (x : (A.site i).Test) :
    Estimate (ρ i) (fun t g => A.residual i (some t) (M i g x)) := by
  induction i using (measure A.rank).wf.induction with
  | h i ih =>
    simp only [A.residual_eq i, LinearMap.sub_apply, ordinary]
    exact (ho i x).sub (H.proper i x fun c => ih (A.next i c) (A.decrease i c))

theorem stable (ho : A.OrdinaryEstimate ρ M) (hs : A.Supported) (i : ι)
    (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit) (x : (A.site i).Test) :
    Estimate (ρ i) (fun t g => A.stable i hq (some t) (M i g x)) ∧
      HasSum (fun t : ℝ≥0 => A.stable i hq (some t.val) x) (A.stable i hq none x) :=
  ⟨H.residual ho i x, hs.hasSum_stable i hq x⟩

theorem endoscopic (ho : A.OrdinaryEstimate ρ M) (hs : A.Supported) (i : ι)
    (x : (A.site i).Test) :
    Estimate (ρ i) (fun t g => A.endoscopic i (some t) (M i g x)) ∧
      HasSum (fun t : ℝ≥0 => A.endoscopic i (some t.val) x) (A.endoscopic i none x) := by
  refine ⟨?_, hs.hasSum_endoscopic i x⟩
  by_cases hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit
  · simp only [A.endoscopic_quasi i hq, ordinary]
    exact ho i x
  · simp only [A.endoscopic_other i hq]
    exact H.proper i x fun c => H.residual ho (A.next i c)

end Compatible
end Diagram
end Langlands.Stabilization.Ordinary.Spectral.InvariantInduction
