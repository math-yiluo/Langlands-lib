import Langlands.Stabilization.Global.HeckeConnected

/-! # Proof of the connected stabilization on one adelic component -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

open scoped Classical
open Langlands.Global Langlands.Endoscopy.Global
open Langlands.Stabilization.Ordinary.Spectral
open DiscreteInduction

namespace Langlands.Stabilization.Global
open HeckeSpectrum

universe w u
variable {F : Type} [Field F] [NumberField F] {ι : Type u} {A : Diagram.{w,u} F ι}

namespace HeckeDiagram

/-- The partition of the elliptic classes on the self part. -/
theorem elliptic_inl (S : Setting F) (c : SelfClass S) : elliptic S (.inl c) = c.val := rfl

/-- The partition of the elliptic classes on the proper part. -/
theorem elliptic_inr (S : Setting F) (c : ProperClass S) : elliptic S (.inr c) = c.val := rfl

/-- On a self class the evaluation is the recursive difference. -/
theorem evaluation_inl (i : ι) (t : ℝ) (x : (A.site i).Test) (c : SelfClass (A.site i).S) :
    A.evaluation i t x (elliptic _ (.inl c)) = A.residual i t x := by
  rw [elliptic_inl, Diagram.evaluation, full, dite_eq_right (not_not.mpr c.property)]

/-- On a proper class the evaluation is the transferred term. -/
theorem evaluation_inr (i : ι) (t : ℝ) (x : (A.site i).Test) (c : ProperClass (A.site i).S) :
    A.evaluation i t x (elliptic _ (.inr c)) = A.transferred i c t x := by
  rw [elliptic_inr, Diagram.evaluation, full, dite_eq_left c.property]

namespace Principal
variable {D : HeckeDiagram A} {i : ι} (P : D.Principal i)

/-- A self class is the principal class at a quasisplit site, so it lies in `P.self`. -/
theorem mem_self (c : SelfClass (A.site i).S) : c ∈ P.self := by
  obtain ⟨hq, h, hc⟩ := c.property
  rw [self, dite_eq_left hq, Finset.mem_singleton]
  exact Subtype.ext hc

/-- The full weighted elliptic sum and its evaluations at a nonnegative radius. -/
theorem identity (hP : HeckeProperStatement.{w,u}) (hD : D.Inputs)
    (hC : ¬ (A.site i).S.G.toMultipleGroup.IsQuasiSplit →
      ∀ t, 0 ≤ t → HeckeDiagram.Comparison A i t)
    (t : ℝ) (ht : 0 ≤ t) : P.Identity t := by
  have hp := hP D hD i t ht
  have hend : A.endoscopic i t = (A.site i).ordinary t := by
    by_cases hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit
    · exact A.endoscopic_quasi i hq t
    · obtain ⟨W, hW⟩ := hC hq t ht
      exact (A.endoscopic_eq_iff_above i t W).mpr hW
  refine ⟨fun f => ?_, fun e f g h => ?_, fun S hS f e he => ?_, fun S hS f g hm => ?_⟩
  · have h := A.endoscopic_hasSum i P.relevant P.unit t ((D.C i).extend f)
    rw [hend] at h
    exact h
  · rcases e with c | c
    · rw [evaluation_inl]
      change D.residual i t f = D.residual i t g
      apply hD.stable i c.property.1 t ht
      have h' : (P.M c).orbital f = (D.X i).stable g := h
      rwa [P.orbital c] at h'
    · rw [evaluation_inr]
      exact hp.transfer c f g h
  · rcases e with c | c
    · exact absurd (Finset.inl_mem_disjSum.mpr (P.mem_self c)) he
    · rw [evaluation_inr]
      exact hp.vanishes S hS f c fun hc => he (Finset.inr_mem_disjSum.mpr hc)
  · change (D.C i).invariant t (includeLevel f) =
      ∑ e ∈ P.self.disjSum (D.active i S), P.system.iota e * P.forms t e (g e)
    rw [Finset.sum_disjSum]
    have hprop : (D.proper i).Matching S f (fun c => g (.inr c)) :=
      fun c hc => hm (.inr c) (Finset.inr_mem_disjSum.mpr hc)
    by_cases hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit
    · have hsub := hp.subtract S hS f _ hprop
      rw [LinearMap.sub_apply] at hsub
      let c₀ : SelfClass (A.site i).S :=
        ⟨Setting.ClassesWith.mk (A.site i).S.principal (P.relevant hq), hq, P.relevant hq, rfl⟩
      have hself : P.self = {c₀} := by rw [self, dite_eq_left hq]
      have h₁ : ((A.site i).S.iota c₀.val : ℂ) = 1 := by
        rw [P.unit c₀.val c₀.property, Rat.cast_one]
      have h₂ : D.residual i t (g (.inl c₀)) = D.residual i t (includeLevel f) := by
        refine (hD.stable i hq t ht _ _ ?_).symm
        have h' : (P.M c₀).orbital (includeLevel f) = (D.X i).stable (g (.inl c₀)) :=
          hm (.inl c₀) (Finset.inl_mem_disjSum.mpr (P.mem_self c₀))
        rwa [P.orbital c₀] at h'
      rw [hself, Finset.sum_singleton]
      change _ = ((A.site i).S.iota c₀.val : ℂ) * D.residual i t (g (.inl c₀)) +
        ∑ c ∈ D.active i S, ((A.site i).S.iota c.val : ℂ) * D.lower i t c (g (.inr c))
      rw [h₁, one_mul, h₂]
      exact eq_add_of_sub_eq' hsub
    · obtain ⟨-, htot⟩ := hp.other hq (hC hq t ht)
      rw [self, dite_eq_right hq, Finset.sum_empty, zero_add]
      exact htot S hS f _ hprop

/-- The inputs of the comparison by Hecke classes for the full system. -/
theorem stabilizes (hP : HeckeProperStatement.{w,u}) (hD : D.Inputs)
    (hC : ¬ (A.site i).S.G.toMultipleGroup.IsQuasiSplit →
      ∀ t, 0 ≤ t → HeckeDiagram.Comparison A i t) :
    P.system.Stabilizes (D.C i).invariant (D.R i) P.forms where
  admissible :=
    { lifts := fun e => match e with
        | .inl c => P.lifts c
        | .inr c => (hD.admissible i).lifts c
      level := fun S hS e he => match e, he with
        | .inl c, _ => P.level S hS c
        | .inr c, he => (hD.admissible i).level S hS c (Finset.inr_mem_disjSum.mp he)
      inactive := fun S hS f e he => match e, he with
        | .inl c, he => absurd (Finset.inl_mem_disjSum.mpr (P.mem_self c)) he
        | .inr c, he => (hD.admissible i).inactive S hS f c
            fun hc => he (Finset.inr_mem_disjSum.mpr hc) }
  trace := hD.trace i
  total := fun t ht => (P.identity hP hD hC t ht).finite
  stable := fun t ht e => match e with
    | .inl c => (hP D hD i t ht).quasi c.property.1
    | .inr c => (hP D hD i t ht).children c

end Principal
end HeckeDiagram

/-- Arthur (3.2.3) on one connected component at every nonnegative radius. -/
theorem heckeConnected : HeckeConnectedStatement.{w,u} := by
  intro hP F _ _ ι A D hD i P hC
  exact ⟨P.identity hP hD hC, P.stabilizes hP hD hC⟩

end Langlands.Stabilization.Global
