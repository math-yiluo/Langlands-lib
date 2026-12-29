import Langlands.Stabilization.Global.LiftedDescent

/-! # Proof of the supplementary trace identification -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.Global
universe d a₁ b₁ c₁ y t z x

private theorem proportional (avg : LiftedAverageStatement.{0,z,y,z,t})
    (ideal : TraceClassIdealStatement.{y,y}) (lin : OperatorTraceLinearityStatement.{y})
    (cyc : OperatorTraceCyclicityStatement.{z,y})
    {H H' : Type} [Group H] [Group H'] [TopologicalSpace H] [TopologicalSpace H']
    {M : HaarData H} {N : HaarData H'} {Q : Submodule ℂ (H → ℂ)} {V : Submodule ℂ (H' → ℂ)}
    {T : LiftedTrace.{y} M Q} {S : LiftedTrace.{z} N V} {r : S.extension}
    {X : Type x} {f : X → Q} {g : X → V} (h : T.Pullback S r f g) :
    ∃ c : ℂ, ∀ i, T.value (f i) = c * S.atLift r (g i) := by
  obtain ⟨σ,a,c,ht,hf⟩ := h
  refine ⟨c * a, fun i => ?_⟩
  have hp := (avg ideal lin cyc).1 T (fun _ : Unit => S) (fun _ => r)
    (fun _ => σ) (fun _ => a) (fun _ => c) (fun _ => ht) (fun _ => g i) (f i)
    (fun h => by simp [hf i h])
  simpa only [Fintype.sum_unique, mul_assoc] using hp

open LocalFamily.Expansion

private def Detected {A : LocalFamily.{d,a₁}} {P : LocalFamily.Expansion.{d,a₁,b₁,c₁} A}
    (X : Marked.{d,a₁,b₁,c₁,z} P) (φ : A.Fam → ℂ) : Prop :=
  ∃ j : X.1.J, ¬X.2 j ∧ ∃ c : ℂ, ∀ F, φ F = c * X.1.trace j F

theorem liftedDescent : LiftedDescentStatement.{d,a₁,b₁,c₁,y,t,z} := by
  intro avg avg' ideal ideal' lin lin' cyc cyc' A P R central H _ _ M Q T f hp hn
  obtain ⟨B,D,h,hm,a,r,e,hf,hr,hi,hc⟩ := hp
  change Detected (P := P) ⟨R,central⟩ (fun X => T.value (f X))
  rw [hm]
  refine ⟨⟨a,r,e⟩, ?_, ?_⟩
  · intro htriv
    obtain ⟨G,_,p,q,hker,hconj⟩ := hr
    have he := hi htriv
    rw [he,map_one] at hconj
    apply hn
    rw [← hker]
    exact isConj_one_right.mp hconj.symm
  · obtain ⟨w,hw⟩ := proportional avg ideal lin cyc hf
    choose c hc' using fun k => proportional avg' ideal' lin' cyc' (hc k)
    refine ⟨w * ∑ k, (D.γ ⟨a,r,k⟩ : ℂ) * c k, fun X => ?_⟩
    refine (hw X).trans ?_
    rw [D.constantTerm, mul_assoc, Finset.sum_mul]
    apply congrArg (w * ·)
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc]
    exact congrArg ((D.γ ⟨a,r,k⟩ : ℂ) * ·) (hc' k X)

end Langlands.Stabilization.Global
