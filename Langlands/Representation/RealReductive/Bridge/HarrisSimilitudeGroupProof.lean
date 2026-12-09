import Langlands.Representation.RealReductive.Bridge.HarrisSimilitude
import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeCompact
import Langlands.Shimura.Unitary.HarrisRealMultiplierPositive
import Mathlib.GroupTheory.Index

/-! # The group comparison for the Harris real similitude group -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

open Langlands.Shimura Langlands.Shimura.KottwitzReal
open scoped TensorProduct

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points D.rationalInvolution ℝ
local notation "R" => harrisSimilitude D C
local notation "K" => (harrisSimilitude D C).maximalCompact
local notation "K∞" => D.archimedeanCentralizer C
local notation "ν" => multiplier D.rationalInvolution

/-- Inside the Cartan compact subgroup the Harris stabilizer is the multiplier-one fibre. -/
theorem mem_harrisStabilizer_iff_multiplier_eq_one
    {g : G} (hg : letI : Module.Finite ℚ A := D.finite_rat; g ∈ K) :
    g ∈ K∞ ↔ ν g = 1 := by
  let : Module.Finite ℚ A := D.finite_rat
  let x : normOne σ := ⟨g, harrisSimilitude_maximalCompact_le_normOne D C hg⟩
  have hx : x ∈ harrisSimilitudeNormOneCompact D C := hg
  have hker := normOneCompactStabilizer_eq_inf_multiplierKernel D C
    (harrisSimilitudeNormOneCompact D C) (isCompact_harrisSimilitude_cartanOnNormOne D C)
    (normOneCompactStabilizer_le_harrisSimilitude_cartanOnNormOne D C)
  change x ∈ normOneCompactStabilizer D C ↔ x ∈ normOneMultiplierKernel σ
  rw [← hker]
  exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

/-- A negative real multiplier forces the exceptional Harris signature. -/
theorem harris_rank_two_of_multiplier_eq_neg_one {g : G} (hg : ν g = -1) :
    n = 2 ∧ ∀ τ : E →+* ℝ, τ = C.distinguished := by
  have hr : ¬ (3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished) := by
    intro hr
    have hp := D.realMultiplier_positive C hr g
    change 0 < (ν g : ℝ) at hp
    rw [hg] at hp
    norm_num at hp
  exact ⟨by have := C.rank_gt_one
            have := fun h : 3 ≤ n => hr (Or.inl h)
            omega,
    fun τ => not_not.mp fun hτ => hr (Or.inr ⟨τ, hτ⟩)⟩

set_option maxHeartbeats 500000 in
/-- A Cartan fixed point of multiplier `-1` conjugates the Kottwitz homomorphism
to its complex conjugate. -/
theorem harris_kottwitz_conj_of_multiplier_eq_neg_one {g : G}
    (hg : letI : Module.Finite ℚ A := D.finite_rat; g ∈ K) (hν : ν g = -1) (z : ℂ) :
    (g.val.1 : ℝ ⊗[ℚ] A) * D.kottwitzRealHom C z =
      D.kottwitzRealHom C (star z) * (g.val.1 : ℝ ⊗[ℚ] A) := by
  let : Module.Finite ℚ A := D.finite_rat
  let H := D.realPositiveKottwitzHom C
  let h := D.kottwitzRealHom C
  let x : ℝ ⊗[ℚ] A := g.val.1
  have hfix := ((R).mem_maximalCompact g).mp hg
  have he := (congrArg (fun p : G => (p.val.1 : ℝ ⊗[ℚ] A)) hfix).symm.trans
    (similitudeReal_cartan_fst_eq_smul σ H g)
  change x = (ν g : ℝ)⁻¹ • (h (-Complex.I) * x * h Complex.I) at he
  simp only [hν, Units.val_neg, Units.val_one, inv_neg, inv_one, neg_smul, one_smul] at he
  have hI : x * h Complex.I = h (-Complex.I) * x := by
    calc
      x * h Complex.I = -(h (-Complex.I) * x * h Complex.I) * h Complex.I :=
        congrArg (· * h Complex.I) he
      _ = h (-Complex.I) * x := by
        rw [neg_mul, mul_assoc (h (-Complex.I) * x), ← map_mul, Complex.I_mul_I]
        simp only [map_neg, map_one, mul_neg, mul_one, neg_neg]
  have hz : (algebraMap ℝ ℂ z.re + algebraMap ℝ ℂ z.im * Complex.I) = z :=
    Complex.re_add_im z
  have hz' : (algebraMap ℝ ℂ z.re + algebraMap ℝ ℂ z.im * (-Complex.I)) = star z := by
    change _ = (starRingEnd ℂ) z
    simpa only [map_add, map_mul, Complex.conjAe_coe, Complex.coe_algebraMap,
      Complex.conj_ofReal, Complex.conj_I]
      using congrArg Complex.conjAe hz
  change x * h z = h (star z) * x
  conv_lhs => rw [← hz]
  rw [← hz']
  simp only [map_add, map_mul, h.commutes, mul_add, add_mul]
  congr 1
  · exact (Algebra.commutes z.re x).symm
  · rw [← mul_assoc x, (Algebra.commutes z.im x).symm, mul_assoc, hI, ← mul_assoc]

set_option maxHeartbeats 800000 in
/-- The positive split component is central, and the multiplier gives the cosets
of the compact part of the Harris stabilizer inside the Cartan compact subgroup. -/
theorem harrisSimilitudeGroupBridge : HarrisSimilitudeGroupBridge D C := by
  let : Module.Finite ℚ A := D.finite_rat
  refine ⟨fun a ha => mem_archimedeanCentralizer_of_mem_center D C a
    (harrisSimilitude_splitComponent_le_center D C ha), ?_, ?_⟩
  · intro k hk
    let c : normOneCompactStabilizer D C := normOneCompactProjection D C ⟨k, hk⟩
    let r : positiveRealScalars := ⟨scale σ k, scale_mem_positiveRealScalars σ k⟩
    refine ⟨scalarPoint σ r.val, ?_, c.val.val, ?_, ?_⟩
    · exact (mem_harrisSimilitude_splitComponent D C).mpr ⟨r, rfl⟩
    · have hc : c.val ∈ normOneCompactStabilizer D C := c.property
      have hK : c.val ∈ harrisSimilitudeNormOneCompact D C :=
        normOneCompactStabilizer_le_harrisSimilitude_cartanOnNormOne D C hc
      exact ⟨hc, hK⟩
    · change k = scalarPoint σ (scale σ k) * (normalized σ k).val
      exact (scalarPoint_mul_normalized σ k).symm
  · have hsign (g : G) (hg : g ∈ K) : ν g = 1 ∨ ν g = -1 :=
      multiplier_eq_one_or_neg_one_normOne D
        ⟨g, harrisSimilitude_maximalCompact_le_normOne D C hg⟩
    have hindex : (K∞ ⊓ K).relIndex K ∣ 2 := by
      apply Subgroup.relIndex_dvd_two_iff.mpr
      by_cases h : ∃ a ∈ K, ν a = -1
      · obtain ⟨a, ha, hνa⟩ := h
        refine ⟨a, ha, fun g hg => ?_⟩
        rcases hsign g hg with hνg | hνg
        · exact Or.inr ⟨(mem_harrisStabilizer_iff_multiplier_eq_one D C hg).mpr hνg, hg⟩
        · have hga : g * a ∈ K := (K).mul_mem hg ha
          refine Or.inl ⟨(mem_harrisStabilizer_iff_multiplier_eq_one D C hga).mpr ?_, hga⟩
          rw [map_mul, hνg, hνa]
          simp
      · refine ⟨1, (K).one_mem, fun g hg => Or.inr ⟨?_, hg⟩⟩
        exact (mem_harrisStabilizer_iff_multiplier_eq_one D C hg).mpr
          ((hsign g hg).resolve_right (fun hνg => h ⟨g, hg, hνg⟩))
    refine ⟨Nat.pos_of_ne_zero ?_, Nat.le_of_dvd (by decide) hindex⟩
    intro hz
    rw [hz] at hindex
    exact (by decide : ¬ (0 : ℕ) ∣ 2) hindex

end Langlands.RealReductive.Bridge
