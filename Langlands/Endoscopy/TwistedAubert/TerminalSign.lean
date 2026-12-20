import Langlands.Endoscopy.TwistedAubert.EulerTrace
import Mathlib.RepresentationTheory.Irreducible

/-! # Detecting the sign on the last quotient of a twisted resolution -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.TraceDiagram
open BaseChange MeasureTheory HarmonicAnalysis
universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G] (C : TraceDiagram.{u,v} G)
  {Y : Type w} [AddCommGroup Y] [Module ℂ Y] {π : Representation ℂ G Y}

/-- Agreement on one lift of a nonzero vector of the last quotient.
The factor `(-1)^m` compensates the degree in the Euler trace. -/
def Detects (m : ℕ) (q : (C.ρ m).IntertwiningMap π) (A : Module.End ℂ Y)
    (β : ℂ) : Prop :=
  ∃ v, q v ≠ 0 ∧ q (C.op m v) = ((-1 : ℂ)^m * β) • A (q v)

private theorem op_boundary (m : ℕ) (v : C.V m) (hv : v ∈ C.boundary m) :
    C.op m v ∈ C.boundary m := by
  cases m with
  | zero =>
    change v = 0 at hv
    change C.op 0 v = 0
    rw [hv, map_zero]
  | succ i =>
    obtain ⟨x,rfl⟩ := hv
    exact ⟨C.op i x, (C.comm i x).symm⟩

theorem op_quotient (m : ℕ) (q : (C.ρ m).IntertwiningMap π)
    (hq : C.Resolves m q) {v w : C.V m} (h : q v = q w) :
    q (C.op m v) = q (C.op m w) := by
  have hvw : v - w ∈ C.boundary m := by
    rw [hq.2.1]
    change q (v - w) = 0
    rw [map_sub, h, sub_self]
  have h' := C.op_boundary m _ hvw
  rw [hq.2.1] at h'
  change q (C.op m (v - w)) = 0 at h'
  rwa [map_sub, map_sub, sub_eq_zero] at h'

theorem op_signed (m : ℕ) (hirr : π.IsIrreducible) (q : (C.ρ m).IntertwiningMap π)
    (hq : C.Resolves m q) (θ : G → G) (A : Module.End ℂ Y)
    (ht : ∀ g v, C.op m (C.ρ m g v) = C.ρ m (θ g) (C.op m v))
    (hA : ∀ g y, A (π g y) = π (θ g) (A y)) (β : ℂ) (hβ : C.Detects m q A β)
    (w : C.V m) : q (C.op m w) = ((-1 : ℂ)^m * β) • A (q w) := by
  let a := (-1 : ℂ)^m * β
  let S : Subrepresentation π := {
    toSubmodule := {
      carrier := {y | ∃ v, q v = y ∧ q (C.op m v) = a • A y}
      zero_mem' := ⟨0, map_zero q, by simp⟩
      add_mem' := by
        rintro x y ⟨u,rfl,hu⟩ ⟨v,rfl,hv⟩
        exact ⟨u + v, map_add q _ _, by rw [map_add, map_add, hu, hv, map_add, smul_add]⟩
      smul_mem' := by
        rintro c y ⟨v,rfl,hv⟩
        exact ⟨c • v, map_smul q _ _, by rw [map_smul, map_smul, hv, map_smul, smul_comm]⟩
    }
    apply_mem_toSubmodule := by
      rintro g y ⟨v,rfl,hv⟩
      refine ⟨C.ρ m g v, q.isIntertwining _ _ g v, ?_⟩
      rw [ht, q.isIntertwining _ _, hv, map_smul, hA]
  }
  have hs : S = ⊤ := by
    rcases eq_bot_or_eq_top S with h | h
    · obtain ⟨v,hv,he⟩ := hβ
      have hv' : q v ∈ S := ⟨v,rfl,he⟩
      rw [h] at hv'
      exact (hv hv').elim
    · exact h
  have hw : q w ∈ S := by rw [hs]; trivial
  obtain ⟨v,hv,he⟩ := hw
  exact (C.op_quotient m q hq hv.symm).trans he

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]

/-- The trace identity follows from a single comparison on the last quotient. -/
theorem alternating_signed (m : ℕ) (hirr : π.IsIrreducible) (hπ : IsAdmissible π)
    (q : (C.ρ m).IntertwiningMap π) (hq : C.Resolves m q)
    (θ : G → G) (A : Module.End ℂ Y)
    (ht : ∀ g v, C.op m (C.ρ m g v) = C.ρ m (θ g) (C.op m v))
    (hA : ∀ g y, A (π g y) = π (θ g) (A y)) (β : ℂ) (hβ : C.Detects m q A β)
    (f : SchwartzBruhat G) :
    C.alternating μ m f = β * twistedDistribution μ π hπ A f := by
  rw [C.alternating_eq μ m hπ q hq (((-1 : ℂ)^m * β) • A)
    (C.op_signed m hirr q hq θ A ht hA β hβ), twistedDistribution_smul,
    LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, ← mul_assoc, ← mul_pow]
  simp

end Langlands.Endoscopy.TwistedAubert.TraceDiagram
