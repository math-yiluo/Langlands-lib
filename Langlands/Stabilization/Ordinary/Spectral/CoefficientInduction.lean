import Langlands.Stabilization.Ordinary.Spectral.StableCoefficients
import Langlands.Stabilization.Ordinary.Spectral.SliceRegrouping

/-! # Induction on the support of the quasisplit subtraction -/

noncomputable section

set_option maxHeartbeats 1800000

open scoped Classical NNReal
open Langlands.Global Langlands.Endoscopy.Global Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters

universe w u v z y
variable {F : Type} [Field F] [NumberField F] {ι : Type u} {A : Diagram.{w,u} F ι}
  (P : Parameters.{w,u,v} A)

/-- The two families of character coordinates, indexed separately at
each site, radius and infinitesimal character. -/
structure Characters where
  rep : ∀ i t ν, Extension.{w,u,v,z} P i t ν
  basis : ∀ i, (A.site i).S.G.toMultipleGroup.IsQuasiSplit →
    ∀ t ν, StableFamily.{w,u,v,z} P i t ν

namespace Characters

variable {P} (C : P.Characters)

abbrev child (i : ι) (t : ℝ) (c : ProperClass (A.site i).S) (μ : P.Ω (A.next i c)) :=
  C.basis (A.next i c) (A.link i c).target_quasi (t + (A.link i c).shift) μ

/-- Only stable characters of the auxiliary groups enter the transfer condition. -/
def Transfers (i : ι) (t : ℝ) (ν : P.Ω i) (U : Submodule ℂ (A.site i).Test) : Prop :=
  ∀ c μ, P.push i c μ = ν → ∀ φ ∈ (C.child i t c μ).stable, ∀ x ∈ U,
    (C.child i t c μ).chars.eval ((A.link i c).valid.representative x) φ = 0

/-- The inverse change of basis is needed only on ordinary support.
The forward change of basis applies to the entire endoscopic family. -/
structure Compatible : Prop where
  inverse : ∀ i hq t ν x, x ∈ (C.basis i hq t ν).chars.eval.ker →
    ∀ π, (C.rep i t ν).chars.eval x ((C.rep i t ν).loc π) = 0
  forward : ∀ i hq t ν,
    (C.rep i t ν).chars.eval.ker ≤ (C.basis i hq t ν).chars.eval.ker
  image : ∀ i hq t ν, C.Transfers i t ν (C.basis i hq t ν).chars.eval.ker
  other : ∀ i, ¬ (A.site i).S.G.toMultipleGroup.IsQuasiSplit →
    ∀ t ν, C.Transfers i t ν (C.rep i t ν).chars.eval.ker

/-- Induction input from strictly lower groups, restricted to labels
above the one in question. -/
def Lower (i : ι) (t : ℝ) (ν : P.Ω i) : Prop :=
  ∀ c μ, P.push i c μ = ν →
    (C.child i t c μ).Factors ∧ (C.child i t c μ).Supported

variable {C} {i : ι} {t : ℝ} {ν : P.Ω i}

theorem Lower.proper_kernel (h : C.Lower i t ν) {U : Submodule ℂ (A.site i).Test}
    (hu : C.Transfers i t ν U) : U ≤ (P.properSlice i id ν t).ker := by
  intro x hx
  change A.combine i (P.auxiliarySlice i id ν t) x = 0
  rw [A.combine_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  unfold term
  apply mul_eq_zero_of_right
  apply (P.auxiliarySlice_hasSum i id ν t c _).unique
  refine hasSum_zero.congr_fun fun μ => ?_
  obtain ⟨hf, hs⟩ := h c μ.val μ.property
  have he := (C.child i t c μ.val).stable_expansion hf hs
    ((A.link i c).valid.representative x)
  have hz := he.unique (hasSum_zero.congr_fun fun φ => by
    rw [hu c μ.val μ.property _ φ.property x hx, mul_zero])
  exact hz

theorem Lower.factors (h : C.Lower i t ν) (hc : C.Compatible)
    (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit) :
    (C.basis i hq t ν).Factors := by
  intro x hx
  have hp := LinearMap.mem_ker.mp (h.proper_kernel (hc.image i hq t ν) hx)
  rw [LinearMap.mem_ker, P.residualSlice_eq, LinearMap.sub_apply, hp, sub_zero,
    (C.rep i t ν).trace_eval]
  simp only [hc.inverse i hq t ν x hx, mul_zero, tsum_zero]

theorem Lower.endoscopic_kernel (h : C.Lower i t ν) (hc : C.Compatible) :
    (C.rep i t ν).chars.eval.ker ≤ (P.endoscopicSlice i id ν t).ker := by
  by_cases hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit
  · rw [P.endoscopicSlice_quasi i hq]
    exact (C.rep i t ν).trace_kernel
  · rw [endoscopicSlice, ite_eq_right hq, add_zero]
    exact h.proper_kernel (hc.other i hq t ν)

variable (C) (R : P.Radii)

/-- Geometric comparisons and separation on a family of finite levels
for each quasisplit slice. -/
def Compared : Prop :=
  ∀ i hq t, 0 ≤ t → ∀ ν, ∃ L : OrbitalLevels.{w,y} (A.site i),
    (C.basis i hq t ν).Separates L ∧ ∀ j, R.Vanishes hq t (L.model j)

variable {C R}

theorem Compared.induction (h : C.Compared R) (hc : C.Compatible)
    (i : ι) (t : ℝ) (ht : 0 ≤ t) (ν : P.Ω i) :
    C.Lower i t ν ∧ ∀ hq, (C.basis i hq t ν).Factors ∧ (C.basis i hq t ν).Supported := by
  induction i using (measure A.rank).wf.induction generalizing t with
  | h i ih =>
    have hl : C.Lower i t ν := fun c μ _ =>
      (ih (A.next i c) (A.decrease i c) _ (add_nonneg ht (A.link i c).shift.coe_nonneg)
        μ).2 (A.link i c).target_quasi
    refine ⟨hl, fun hq => ?_⟩
    obtain ⟨L, hs, hv⟩ := h i hq t ht ν
    have hf := hl.factors hc hq
    exact ⟨hf, (C.basis i hq t ν).supported_of_comparison L hf hs R ht hv⟩

end Characters

end Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters
