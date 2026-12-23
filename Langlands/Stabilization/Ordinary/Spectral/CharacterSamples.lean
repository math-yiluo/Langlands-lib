import Langlands.Stabilization.Ordinary.Spectral.SliceElimination
import Langlands.Stabilization.Ordinary.Spectral.RecursiveBounds

/-! # Finitely many local evaluations for recursively transferred discrete slices -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 350000

open scoped Classical
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters

open AdelicDiscrete DiscretePowers

universe w u v z
variable {F : Type} [Field F] [NumberField F] {ι : Type u} {A : Diagram.{w,u} F ι}
  (P : Parameters.{w,u,v} A) {Λ : Type z} {E X : Type*}

/-- For a local family of tests, a finite set of values of `φ` detects the
ordinary characters of the specified label. Repeat with chosen quotient
lifts at the finitely many relevant proper classes. -/
inductive Sampled (φ : E → X → ℂ) (ω : Λ) :
    ∀ i, (P.Ω i → Λ) → ℝ → (E → (A.site i).Test) → Prop where
  | mk {i : ι} {p : P.Ω i → Λ} {t : ℝ} {a : E → (A.site i).Test}
      (s : Finset X)
      (direct : ∀ f, (∀ x ∈ s, φ f x = 0) → ∀ π : (A.site i).data.Support t,
        label (fun j => p ∘ P.coord i j) π = ω →
        character (A.site i).data ((A.site i).data.tag π) (a f) = 0)
      (C : Finset (ProperClass (A.site i).S))
      (active : ∀ f, (∀ x ∈ s, φ f x = 0) → A.active i (a f) ⊆ C)
      (lower : P.SliceNull i p ω t)
      (g : ∀ c : C, E → (A.site (A.next i c.val)).Test)
      (lift : ∀ c f, (A.link i c.val).levels.kernel.mkQ (g c f) =
        (A.link i c.val).valid.transferMap (a f))
      (child : ∀ c, Sampled φ ω (A.next i c.val) (p ∘ P.push i c.val)
        (t + (A.link i c.val).shift) (g c)) :
      Sampled φ ω i p t a

variable {P} {φ : E → X → ℂ} {i : ι} {p : P.Ω i → Λ} {ω : Λ} {t : ℝ}
  {a : E → (A.site i).Test}

/-- One finite union of spectral sample sets suffices for the ordinary,
residual and endoscopic forms on the whole family of local tests. -/
theorem Sampled.vanish (h : P.Sampled φ ω i p t a) :
    ∃ s : Finset X, ∀ f, (∀ x ∈ s, φ f x = 0) →
      P.traceSlice i p ω t (a f) = 0 ∧ P.residualSlice i p ω t (a f) = 0 ∧
        P.endoscopicSlice i p ω t (a f) = 0 := by
  induction h with
  | @mk i p t a s direct C active lower g lift child ih =>
    choose S hS using ih
    refine ⟨s ∪ Finset.univ.biUnion S, fun f hf => ?_⟩
    have hs : ∀ x ∈ s, φ f x = 0 := fun x hx => hf x (Finset.mem_union_left _ hx)
    have ht : P.traceSlice i p ω t (a f) = 0 := by
      by_contra hn
      obtain ⟨π, hπ, he⟩ := P.trace_witness i p ω t (a f) hn
      exact he (direct f hs π hπ)
    have child_zero (d : C) :
        P.residualSlice (A.next i d.val) (p ∘ P.push i d.val) ω (t + (A.link i d.val).shift)
          ((A.link i d.val).valid.representative (a f)) = 0 := by
      have hd := (hS d f (fun x hx => hf x (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ d, hx⟩)))).2.1
      exact (SliceNull.congr (x := a f) (f := g d f) ω lower d.val (lift d f)).trans hd
    have hp : P.properSlice i p ω t (a f) = 0 := by
      rw [properSlice, combine_apply]
      apply Finset.sum_eq_zero
      intro c hc
      rw [term]
      apply mul_eq_zero_of_right
      have dc : c ∈ C := active f hs hc
      with_reducible exact child_zero ⟨c, dc⟩
    refine ⟨ht, ?_, ?_⟩
    · rw [P.residualSlice_eq, LinearMap.sub_apply, ht, hp, sub_zero]
    · by_cases hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit
      · rw [P.endoscopicSlice_quasi i hq, ht]
      · rw [endoscopicSlice, ite_eq_right hq, add_zero, hp]

variable {M : (A.site i).data.Level} {ω₀ : P.Ω i} {b : E → M.Tests}

/-- Both comparisons on a level vanish on the same kernel. -/
theorem Sampled.comparisons (h : P.Sampled φ ω₀ i id t (fun f => extend M (b f))) :
    ∃ s : Finset X, ∀ f, (∀ x ∈ s, φ f x = 0) →
      P.differenceForm i t M ω₀ (b f) = 0 ∧
      ∀ hq, P.stableForm i hq t M ω₀ (b f) = 0 := by
  obtain ⟨s, hs⟩ := h.vanish
  refine ⟨s, fun f hf => ?_⟩
  obtain ⟨ht, hr, he⟩ := hs f hf
  refine ⟨?_, fun _ => hr⟩
  change P.endoscopicSlice i id ω₀ t (extend M (b f)) -
    P.traceSlice i id ω₀ t (extend M (b f)) = 0
  rw [he, ht, sub_zero]

end Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters
