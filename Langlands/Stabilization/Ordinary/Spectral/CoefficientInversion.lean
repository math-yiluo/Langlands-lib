import Langlands.Stabilization.Ordinary.Spectral.CoefficientTransfer

/-! # Inverting the principal contribution on the discrete domain -/

noncomputable section

set_option maxHeartbeats 1800000

open scoped Classical
open Langlands.Global Langlands.Endoscopy.Global Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters

universe w u v
variable {F : Type} [Field F] [NumberField F] {ι : Type u} {A : Diagram.{w,u} F ι}
  {P : Parameters.{w,u,v} A} {i : ι} {t : ℝ} {ν : P.Ω i}

namespace StableFamily

variable (B : P.StableFamily i t ν) (E : P.Extension i t ν)

/-- A column lifting a single endoscopic coordinate to the enlarged
ordinary domain. -/
def column (φ : B.Index) : E.Index →₀ ℂ := E.chars.eval (B.chars.test φ)

theorem right_inverse (hf : E.chars.eval.ker ≤ B.chars.eval.ker) (φ ψ : B.Index) :
    HasSum (fun ρ => B.delta E φ ρ * B.column E ψ ρ) (if ψ = φ then 1 else 0) := by
  have h := B.delta_expansion E hf φ (B.chars.test ψ)
  rw [B.chars.eval_test, Finsupp.single_apply] at h
  exact h

theorem inverse_expansion (hi : ∀ x ∈ B.chars.eval.ker,
    ∀ π, E.chars.eval x (E.loc π) = 0) (π : P.AtLabel i t ν) (x : (A.site i).Test) :
    HasSum (fun φ => B.column E φ (E.loc π) * B.chars.eval x φ)
      (E.chars.eval x (E.loc π)) := by
  let d : (A.site i).Test →ₗ[ℂ] ℂ := (Finsupp.lapply (E.loc π)).comp E.chars.eval
  have hd : B.chars.eval.ker ≤ d.ker := fun _ hx => hi _ hx π
  exact B.chars.expansion d hd x

/-- The left inverse identity is only asserted on rows from ordinary support. -/
theorem left_inverse (hi : ∀ x ∈ B.chars.eval.ker, ∀ π, E.chars.eval x (E.loc π) = 0)
    (π : P.AtLabel i t ν) (ρ : E.Index) :
    HasSum (fun φ => B.column E φ (E.loc π) * B.delta E φ ρ)
      (if ρ = E.loc π then 1 else 0) := by
  have h := B.inverse_expansion E hi π (E.chars.test ρ)
  rw [E.chars.eval_test, Finsupp.single_apply] at h
  exact h

/-- The full rectangular transfer matrix determines every coefficient
in the principal term. -/
theorem principal_unique (hf : E.chars.eval.ker ≤ B.chars.eval.ker) (hb : B.Factors)
    (b : B.Index → ℂ) (h : ∀ ρ, HasSum (fun φ => b φ * B.delta E φ ρ)
      (E.ordinary ρ - P.properSlice i id ν t (E.chars.test ρ))) : b = B.coeff := by
  let d := (Finsupp.linearCombination ℂ b).comp B.chars.eval
  have hd : B.chars.eval.ker ≤ d.ker := by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero]
  have ht (φ : B.Index) : d (B.chars.test φ) = b φ := by
    simp [d, Finsupp.linearCombination_single]
  have he : d = P.residualSlice i id ν t := by
    apply (E.chars.ext_iff _ _ (hf.trans hd) (hf.trans hb)).mpr
    intro ρ
    rw [P.residualSlice_eq, LinearMap.sub_apply, E.trace_test]
    apply (B.chars.expansion d hd (E.chars.test ρ)).unique
    simp only [ht]
    exact h ρ
  funext φ
  rw [← ht, he]
  rfl

end StableFamily

namespace Characters

variable (C : P.Characters)

/-- The principal equations at a quasisplit site with the proper terms
already computed from lower groups. -/
def PrincipalEquations (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit)
    (b : (C.basis i hq t ν).Index → ℂ) : Prop :=
  ∀ ρ : (C.rep i t ν).Index,
    HasSum (fun φ => b φ * (C.basis i hq t ν).delta (C.rep i t ν) φ ρ)
      ((C.rep i t ν).ordinary ρ - ∑' c : ProperClass (A.site i).S,
        ((A.site i).S.iota c.val : ℂ) * C.contribution c ρ)

variable {C}

theorem Lower.principal_iff (h : C.Lower i t ν) (hc : C.Compatible)
    (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit) (b : (C.basis i hq t ν).Index → ℂ) :
    C.PrincipalEquations hq b ↔ b = (C.basis i hq t ν).coeff := by
  have hf := h.factors hc hq
  constructor
  · intro he
    apply (C.basis i hq t ν).principal_unique (C.rep i t ν) (hc.forward i hq t ν) hf
    intro ρ
    rw [← (h.proper_sum ρ).tsum_eq]
    exact he ρ
  · rintro rfl ρ
    rw [(h.proper_sum ρ).tsum_eq]
    exact (C.basis i hq t ν).principal (C.rep i t ν) hf ρ

end Characters

end Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters
