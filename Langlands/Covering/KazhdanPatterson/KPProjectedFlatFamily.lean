import Langlands.Analysis.SeveralComplex.ParametricIntegral
import Langlands.Covering.GenuineBorelCompactIntertwining
import Langlands.Covering.KazhdanPatterson.KPCompactRightAverage
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResidueFiniteEquivariance

/-! # Finite-dimensional projections of translated flat sections -/

noncomputable section

open MeasureTheory Set Langlands.Analysis.CompactHeightAverage
open Langlands.Analysis.SeveralComplex Langlands.CompactRepresentativeWeights
open Langlands.Global Langlands.Global.PrimitiveAdelicHeight Langlands.GeneralLinear
open scoped ContDiff

set_option autoImplicit false

namespace Langlands.Covering.GenuineAutomorphic

variable {K : Type*} [Field K] [NumberField K] {r : ℕ} {E : Type*} [Group E]
  {p : E →* AdelicGL K r} {f f' : E → ℂ} {ν₀ : Fin r → ℂ} {h : E}

theorem flatBorelFamily_mul_heightIncrement
    (he : ∀ x, flatBorelFamily p f' ν₀ x = flatBorelFamily p f ν₀ (x * h))
    (ν : Fin r → ℂ) (x : E) :
    flatBorelFamily p (fun y => Complex.exp (∑ j, (iwasawaHeightIncrement (p h) (p y) j : ℂ) *
      (ν j - ν₀ j)) * f' y) ν x = flatBorelFamily p f ν (x * h) := by
  have hx := he x
  simp only [flatBorelFamily_eq_borelIwasawaHeightCharacter, map_mul,
    borelIwasawaHeightCharacter_mul_right] at hx ⊢
  rw [mul_comm _ (borelIwasawaHeightCharacter ν₀ _), mul_assoc] at hx
  have hf := mul_left_cancel₀ (show borelIwasawaHeightCharacter ν₀ (p x) ≠ 0 from
    Complex.exp_ne_zero _) hx
  rw [hf, ← mul_assoc (Complex.exp _) (Complex.exp _), ← Complex.exp_add,
    ← Finset.sum_add_distrib]
  simp only [mul_sub, sub_add_cancel]
  ring

variable [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace (standardCompactPreimage p)] [MeasurableSpace (standardCompactPreimage p)]
  [BorelSpace (standardCompactPreimage p)]
  (μ : Measure (standardCompactPreimage p)) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
  (w : C(standardCompactPreimage p, ℂ))

local notation "B" => standardCompactPreimage p

omit [CompactSpace B] [BorelSpace B] [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
  [IsTopologicalGroup E] in
theorem flatBorelFamily_rightAverage (φ : E → ℂ) (ν : Fin r → ℂ) (x : E) :
    flatBorelFamily p (rightAverage μ (B).subtype w φ) ν x =
      ∫ k : B, w k * flatBorelFamily p φ ν (x * k) ∂μ := by
  rw [flatBorelFamily_eq_borelIwasawaHeightCharacter, rightAverage, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with k
  have hk := congrFun (flatBorelFamily_comp_right_of_mem_standardCompact p ν φ
    (h := k.val) k.2) x
  rw [← hk, flatBorelFamily_eq_borelIwasawaHeightCharacter, mul_left_comm]
  rfl

set_option maxHeartbeats 800000 in
/-- A fixed finite compact weight projects the translated flat family into a
finite-dimensional space of compact-finite sections. -/
theorem exists_projectedFlatFamily (hw : w ∈ finiteWeights)
    (hp : Continuous p) (hs : Function.Surjective p)
    (hf : Continuous f') (hfin : FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun k : B => fun x : E => f' (x * k))))
    (he : ∀ x, flatBorelFamily p f' ν₀ x = flatBorelFamily p f ν₀ (x * h))
    (S : Submodule ℂ (E → ℂ))
    (hS : ∀ χ : (Fin r → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) χ →
      rightAverage μ (B).subtype w (fun x => χ (iwasawaHeightIncrement (p h) (p x)) * f' x) ∈ S) :
    ∃ v : (Fin r → ℂ) → E → ℂ, FiniteDimensional ℂ (Submodule.span ℂ (Set.range v)) ∧
      (∀ ν, v ν ∈ S) ∧ (∀ ν, FiniteDimensional ℂ (Submodule.span ℂ
        (Set.range fun k : B => fun x : E => v ν (x * k)))) ∧
      (∀ x, Differentiable ℂ (fun ν => v ν x)) ∧
      (∀ ν x, flatBorelFamily p (v ν) ν x =
        ∫ k : B, w k * flatBorelFamily p f ν (x * k * h) ∂μ) ∧
      (∀ ν x, flatBorelFamily p (v ν₀) ν x =
        ∫ k : B, w k * flatBorelFamily p f' ν (x * k) ∂μ) := by
  let χ (ν : Fin r → ℂ) (t : Fin r → ℝ) := Complex.exp (∑ j, (t j : ℂ) * (ν j - ν₀ j))
  let A (ν : Fin r → ℂ) (x : E) := χ ν (iwasawaHeightIncrement (p h) (p x))
  have hχ (ν) : ContDiff ℝ (⊤ : ℕ∞) (χ ν) :=
    (ContDiff.sum fun j _ => (Complex.ofRealCLM.contDiff.comp
      (contDiff_apply ℝ (fun _ : Fin r => ℝ) j)).mul contDiff_const).cexp
  have hA (ν) : Continuous (A ν) :=
    continuous_iwasawaHeightShiftProfile hp (hχ ν).continuous (p h)
  let v (ν : Fin r → ℂ) := rightAverage μ (B).subtype w (fun x => A ν x * f' x)
  have hi : Continuous (B).subtype := continuous_subtype_val
  refine ⟨v, finite_rightAverage_mul μ (B).subtype hi w hw hf hfin A hA ?_, fun ν => hS _ (hχ ν),
    fun ν => finite_rightAverage μ (B).subtype hi w hw ((hA ν).mul hf), ?_, ?_, ?_⟩
  · intro x
    obtain ⟨b, k, hx, hb, hk⟩ := exists_isStandardIwasawaFactorization K r (p x)
    obtain ⟨u, hu⟩ := hs k
    refine ⟨x * u⁻¹, ⟨u, show p u ∈ standardCompact K r by rw [hu]; exact hk⟩,
      (inv_mul_cancel_right x u).symm, fun ν y => ?_⟩
    have hb' : p (x * u⁻¹) = b := by rw [map_mul, map_inv, hx, hu, mul_inv_cancel_right]
    unfold A
    rw [map_mul, hb', iwasawaHeightIncrement_mul_left _ hb]
  · intro x
    let F (ν : Fin r → ℂ) (k : B) := w k * (A ν (x * k) * f' (x * k))
    have hc (j : Fin r) : Continuous fun y : E =>
        (iwasawaHeightIncrement (p h) (p y) j : ℂ) :=
      continuous_iwasawaHeightShiftProfile hp
        (Complex.continuous_ofReal.comp (continuous_apply j)) (p h)
    have hF : Continuous (fun z : (Fin r → ℂ) × B => F z.1 z.2) := by
      have hx : Continuous (fun z : (Fin r → ℂ) × B => x * z.2.val) :=
        continuous_const.mul (continuous_subtype_val.comp continuous_snd)
      exact (w.continuous.comp continuous_snd).mul
        ((Continuous.cexp (continuous_finsetSum _ fun j _ => ((hc j).comp hx).mul
          (((continuous_apply j).comp continuous_fst).sub continuous_const))).mul (hf.comp hx))
    rw [← differentiableOn_univ]
    refine differentiableOn_integral_of_bounded μ F isOpen_univ ?_ ?_ ?_
    · intro k
      unfold F A χ
      fun_prop
    · intro ν _
      exact ((hF.comp (continuous_const.prodMk continuous_id)) :
        Continuous (F ν)).aestronglyMeasurable
    · intro T _ hT
      obtain ⟨M, hM⟩ := ((hT.prod (isCompact_univ (X := B))).image hF.norm).bddAbove
      exact ⟨M, fun ν hν k => hM ⟨(ν, k), ⟨hν, mem_univ _⟩, rfl⟩⟩
  · intro ν x
    unfold v
    rw [flatBorelFamily_rightAverage]
    apply integral_congr_ae
    filter_upwards with k
    exact congrArg (w k * ·) (flatBorelFamily_mul_heightIncrement he ν (x * k))
  · intro ν x
    have hv : v ν₀ = rightAverage μ (B).subtype w f' := by simp [v, A, χ]
    rw [hv, flatBorelFamily_rightAverage]

end Langlands.Covering.GenuineAutomorphic
