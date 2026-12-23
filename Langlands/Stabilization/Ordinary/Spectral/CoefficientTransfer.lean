import Langlands.Stabilization.Ordinary.Spectral.CoefficientInduction

/-! # Proper and principal contributions to a discrete coefficient -/

noncomputable section

set_option maxHeartbeats 1800000

open scoped Classical NNReal
open Langlands.Global Langlands.Endoscopy.Global Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters.Characters

open DiscreteCoverage

universe w u v
variable {F : Type} [Field F] [NumberField F] {ι : Type u} {A : Diagram.{w,u} F ι}
  {P : Parameters.{w,u,v} A} (C : P.Characters)
  {i : ι} {t : ℝ} {ν : P.Ω i}

/-- Transfer of one stable auxiliary character to an ordinary coordinate. -/
def factor (c : ProperClass (A.site i).S) (μ : P.Ω (A.next i c))
    (φ : (C.child i t c μ).stable) (ρ : (C.rep i t ν).Index) : ℂ :=
  (C.child i t c μ).chars.eval
    ((A.link i c).valid.representative ((C.rep i t ν).chars.test ρ)) φ.val

theorem factor_expansion (hc : C.Compatible) (c : ProperClass (A.site i).S)
    (μ : P.Ω (A.next i c)) (hμ : P.push i c μ = ν) (φ : (C.child i t c μ).stable)
    (x : (A.site i).Test) :
    HasSum (fun ρ => C.factor c μ φ ρ * (C.rep i t ν).chars.eval x ρ)
      ((C.child i t c μ).chars.eval ((A.link i c).valid.representative x) φ.val) := by
  let d : (A.site i).Test →ₗ[ℂ] ℂ := (Finsupp.lapply φ.val).comp
    ((C.child i t c μ).chars.eval.comp (A.link i c).valid.representative)
  have hd : (C.rep i t ν).chars.eval.ker ≤ d.ker := by
    intro y hy
    by_cases hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit
    · exact hc.image i hq t ν c μ hμ _ φ.property y (hc.forward i hq t ν hy)
    · exact hc.other i hq t ν c μ hμ _ φ.property y hy
  exact (C.rep i t ν).chars.expansion d hd x

/-- The inner sum in the proper term, grouped by the auxiliary infinitesimal character. -/
def contribution (c : ProperClass (A.site i).S) (ρ : (C.rep i t ν).Index) : ℂ :=
  ∑' μ : {μ // P.push i c μ = ν}, ∑' φ : (C.child i t c μ.val).stable,
    (C.child i t c μ.val).coeff φ.val * C.factor c μ.val φ ρ

variable {C}

theorem Lower.character_sum (h : C.Lower i t ν) (c : ProperClass (A.site i).S)
    (μ : P.Ω (A.next i c)) (hμ : P.push i c μ = ν) (ρ : (C.rep i t ν).Index) :
    HasSum (fun φ : (C.child i t c μ).stable =>
      (C.child i t c μ).coeff φ.val * C.factor c μ φ ρ)
      (P.residualSlice (A.next i c) id μ (t + (A.link i c).shift)
        ((A.link i c).valid.representative ((C.rep i t ν).chars.test ρ))) :=
  (C.child i t c μ).stable_expansion (h c μ hμ).1 (h c μ hμ).2 _

theorem Lower.label_sum (h : C.Lower i t ν) (c : ProperClass (A.site i).S)
    (ρ : (C.rep i t ν).Index) :
    HasSum (fun μ : {μ // P.push i c μ = ν} =>
      ∑' φ : (C.child i t c μ.val).stable,
        (C.child i t c μ.val).coeff φ.val * C.factor c μ.val φ ρ)
      (P.auxiliarySlice i id ν t c
        ((A.link i c).valid.representative ((C.rep i t ν).chars.test ρ))) :=
  (P.auxiliarySlice_hasSum i id ν t c _).congr_fun fun μ =>
    (h.character_sum c μ.val μ.property ρ).tsum_eq

theorem Lower.proper_sum (h : C.Lower i t ν) (ρ : (C.rep i t ν).Index) :
    HasSum (fun c : ProperClass (A.site i).S =>
      ((A.site i).S.iota c.val : ℂ) * C.contribution c ρ)
      (P.properSlice i id ν t ((C.rep i t ν).chars.test ρ)) := by
  refine (A.term_summable i (P.auxiliarySlice i id ν t)
    ((C.rep i t ν).chars.test ρ)).hasSum.congr_fun fun c => ?_
  exact congrArg (((A.site i).S.iota c.val : ℂ) * ·) (h.label_sum c ρ).tsum_eq

variable (C)

/-- Proper sum and, in the quasisplit case, the principal term with all
endoscopic indices, before restricting the support at this site. -/
def assembled (ρ : (C.rep i t ν).Index) : ℂ :=
  (∑' c : ProperClass (A.site i).S, ((A.site i).S.iota c.val : ℂ) * C.contribution c ρ) +
    if hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit then
      ∑' φ, (C.basis i hq t ν).coeff φ * (C.basis i hq t ν).delta (C.rep i t ν) φ ρ
    else 0

variable {C}

theorem Lower.assembled_eq (h : C.Lower i t ν) (hc : C.Compatible)
    (ρ : (C.rep i t ν).Index) : C.assembled ρ = (C.rep i t ν).endoscopic ρ := by
  rw [assembled, (h.proper_sum ρ).tsum_eq]
  by_cases hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit
  · rw [dite_eq_left hq, ((C.basis i hq t ν).principal (C.rep i t ν)
      (h.factors hc hq) ρ).tsum_eq, add_sub_cancel, (C.rep i t ν).endoscopic_quasi hq]
  · rw [dite_eq_right hq, Extension.endoscopic, endoscopicSlice, ite_eq_right hq,
      add_zero, add_zero]

theorem Lower.assembled_expansion (h : C.Lower i t ν) (hc : C.Compatible)
    (x : (A.site i).Test) :
    HasSum (fun ρ => C.assembled ρ * (C.rep i t ν).chars.eval x ρ)
      (P.endoscopicSlice i id ν t x) := by
  simp only [h.assembled_eq hc]
  exact (C.rep i t ν).endoscopic_expansion (h.endoscopic_kernel hc) x

theorem Lower.assembled_eq_iff (h : C.Lower i t ν) (hc : C.Compatible)
    (W : Finset (Place F)) :
    (∀ ρ : (C.rep i t ν).Index, C.assembled ρ = (C.rep i t ν).ordinary ρ) ↔
      ∀ M, Refines (A.site i).level M → W ⊆ M.V → ∀ f, P.differenceSliceAt i t M f ν = 0 := by
  rw [← (C.rep i t ν).eq_iff_comparison W (h.endoscopic_kernel hc), funext_iff]
  simp only [h.assembled_eq hc]

end Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters.Characters
