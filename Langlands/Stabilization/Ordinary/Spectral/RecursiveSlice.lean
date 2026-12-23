import Langlands.Stabilization.Ordinary.Spectral.AdelicSlice
import Langlands.Stabilization.Ordinary.Spectral.DiscreteAssembly

/-! Infinitesimal parameters in the recursive discrete distributions. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

open scoped Classical NNReal
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram

open AdelicDiscrete DiscretePowers

universe w u v z
variable {F : Type} [Field F] [NumberField F] {ι : Type u} (A : Diagram.{w,u} F ι)

/-- Coordinates for the canonical characters and the map taking an
auxiliary parameter to its source parameter on each proper link. -/
structure Parameters where
  Ω : ι → Type v
  coord : ∀ i j, InfChar (A.site i).data j → Ω i
  push : ∀ i c, Ω (A.next i c) → Ω i

namespace Parameters

variable {A} (P : Parameters.{w,u,v} A) {Λ : Type z}

/-- Allow a further grouping `p` so that contributions can be tracked
through any number of successive transfers, including many-to-one maps. -/
def traceSlice (i : ι) (p : P.Ω i → Λ) (ω : Λ) : A.Forms i := fun t =>
  ordinarySlice (A.site i).level ((A.site i).estimated t) (fun j => p ∘ P.coord i j) ω

theorem hasSum_traceSlice (i : ι) (p : P.Ω i → Λ) (t : ℝ) (x : (A.site i).Test) :
    HasSum (fun ω => P.traceSlice i p ω t x) ((A.site i).ordinary t x) :=
  hasSum_ordinarySlice (A.site i).level ((A.site i).estimated t) (fun j => p ∘ P.coord i j) x

/-- Apply the subtraction separately at every label, composing the grouping
with the parameter map on the link when descending. -/
def residualSlice : ∀ i, (P.Ω i → Λ) → Λ → A.Forms i :=
  (measure A.rank).wf.fix (C := fun i => (P.Ω i → Λ) → Λ → A.Forms i) fun i rec p ω t =>
    P.traceSlice i p ω t - A.combine i (fun c =>
      rec (A.next i c) (A.decrease i c) (p ∘ P.push i c) ω (t + (A.link i c).shift))

def properSlice (i : ι) (p : P.Ω i → Λ) (ω : Λ) : A.Forms i := fun t =>
  A.combine i fun c => P.residualSlice (A.next i c) (p ∘ P.push i c) ω (t + (A.link i c).shift)

theorem residualSlice_eq (i : ι) (p : P.Ω i → Λ) (ω : Λ) (t : ℝ) :
    P.residualSlice i p ω t = P.traceSlice i p ω t - P.properSlice i p ω t := by
  rw [residualSlice, WellFounded.fix_eq]
  rfl

/-- Summation at each site recovers the unsliced subtraction. -/
theorem hasSum_residualSlice (i : ι) (p : P.Ω i → Λ) (t : ℝ) (x : (A.site i).Test) :
    HasSum (fun ω => P.residualSlice i p ω t x) (A.residual i t x) := by
  induction i using (measure A.rank).wf.induction generalizing t with
  | h i ih =>
    simp only [P.residualSlice_eq, A.residual_eq, LinearMap.sub_apply]
    refine (P.hasSum_traceSlice i p t x).sub ?_
    rw [A.proper_eq_combine]
    unfold properSlice
    apply A.combine_hasSum
    intro c _
    exact ih (A.next i c) (A.decrease i c) (p ∘ P.push i c) _ _

theorem hasSum_properSlice (i : ι) (p : P.Ω i → Λ) (t : ℝ) (x : (A.site i).Test) :
    HasSum (fun ω => P.properSlice i p ω t x) (A.proper i t x) := by
  rw [A.proper_eq_combine]
  unfold properSlice
  apply A.combine_hasSum
  intro c _
  exact P.hasSum_residualSlice (A.next i c) (p ∘ P.push i c) _ _

/-- Proper terms together with the quasisplit subtraction when appropriate. -/
def endoscopicSlice (i : ι) (p : P.Ω i → Λ) (ω : Λ) : A.Forms i := fun t =>
  P.properSlice i p ω t + if (A.site i).S.G.toMultipleGroup.IsQuasiSplit then
    P.residualSlice i p ω t else 0

theorem endoscopicSlice_quasi (i : ι) (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit)
    (p : P.Ω i → Λ) (ω : Λ) (t : ℝ) : P.endoscopicSlice i p ω t = P.traceSlice i p ω t := by
  rw [endoscopicSlice, ite_eq_left hq, P.residualSlice_eq, add_sub_cancel]

theorem hasSum_endoscopicSlice (i : ι) (p : P.Ω i → Λ) (t : ℝ) (x : (A.site i).Test) :
    HasSum (fun ω => P.endoscopicSlice i p ω t x) (A.endoscopic i t x) := by
  by_cases hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit
  · simp only [P.endoscopicSlice_quasi i hq, A.endoscopic_quasi i hq]
    exact P.hasSum_traceSlice i p t x
  · simp only [endoscopicSlice, ite_eq_right hq, add_zero, A.endoscopic_other i hq]
    exact P.hasSum_properSlice i p t x

/-- Exact kernel condition for evaluating each grouped auxiliary slice. -/
def SliceNull (i : ι) (p : P.Ω i → Λ) (ω : Λ) (t : ℝ) : Prop :=
  ∀ c, (A.link i c).levels.kernel ≤ LinearMap.ker
    (P.residualSlice (A.next i c) (p ∘ P.push i c) ω (t + (A.link i c).shift))

theorem slice_match (i : ι) (p : P.Ω i → Λ) (ω : Λ) (t : ℝ) (h : P.SliceNull i p ω t)
    (c : ProperClass (A.site i).S) (j : (A.link i c).levels.I)
    {f : (A.link i c).setup.source.At ((A.link i c).levels.places j)}
    {g : (A.link i c).setup.target.At ((A.link i c).levels.places j)}
    (m : IsTransferAt (A.link i c).transfer ((A.link i c).levels.places j) f g) :
    P.residualSlice (A.next i c) (p ∘ P.push i c) ω (t + (A.link i c).shift)
        ((A.link i c).valid.representative (((A.link i c).levels.source j).adelic f)) =
      P.residualSlice (A.next i c) (p ∘ P.push i c) ω (t + (A.link i c).shift)
        (((A.link i c).levels.target j).adelic g) :=
  (A.link i c).valid.eval_match _ (h c) (i := j) m

theorem lowerNull_of_slices (i : ι) (p : P.Ω i → Λ) (t : ℝ)
    (h : ∀ ω, P.SliceNull i p ω t) : A.LowerNull i t := by
  intro c x hx
  refine LinearMap.mem_ker.mpr ?_
  have hz : (fun ω => P.residualSlice (A.next i c) (p ∘ P.push i c) ω
      (t + (A.link i c).shift) x) = 0 :=
    funext fun ω => LinearMap.mem_ker.mp (h ω c hx)
  have hs := P.hasSum_residualSlice (A.next i c) (p ∘ P.push i c) (t + (A.link i c).shift) x
  rw [hz] at hs
  exact hs.unique hasSum_zero

end Parameters
end Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram
