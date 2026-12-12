import Langlands.Covering.KazhdanPatterson.KPCasselmanIntegralAssembly
import Langlands.Representation.Classification.Tempered

/-! # Estimates on the central quotient for powers of Cartan coefficients -/

noncomputable section

namespace Langlands

open MeasureTheory
open scoped BigOperators ENNReal

universe uG uV uI

namespace KazhdanPatterson

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {I : Type uI} [Fintype I] (π : SmoothRep.{0, uG, uV} ℂ G)
  [MeasurableSpace (G ⧸ Subgroup.center G)] [BorelSpace (G ⧸ Subgroup.center G)]

/-- A Cartan cell estimate for the exponent `2 * t`. Raising the norm to `t`
reduces the assertion to the square-integrability estimate on lattice cells. -/
theorem cartanLatticeMemLp (t : ℝ) (ht : 0 < t)
    (τ : (I → ℕ) → G) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (K : Subgroup G) (T : Set G) (hT : T.Finite)
    (hcover : ∀ g : G, ∃ d : I → ℕ, ∃ k₁ ∈ K, ∃ t ∈ T, ∃ k₂ ∈ K,
      ∃ z ∈ Subgroup.center G, g = k₁ * τ d * t * k₂ * z)
    (c : UnitaryCentralCharacter π.representation)
    (μ : Measure (G ⧸ Subgroup.center G)) [Measure.IsHaarMeasure μ]
    (hvol : ∃ D : ℝ, 0 ≤ D ∧ ∀ (d : I → ℕ) (t : G), t ∈ T →
      μ ((QuotientGroup.mk : G → G ⧸ Subgroup.center G) ''
        DoubleCoset.doubleCoset (τ d * t) K K) ≤ ENNReal.ofReal (D * ∏ i, w i ^ d i))
    (hcoeff : ∀ (φ : SmoothDual π.representation) (v : π),
      ∃ a : I → ℝ, (∀ i, 0 ≤ a i ∧ a i ^ 2 * (w i) ^ t⁻¹ < 1) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : I → ℕ) (k₁ : G), k₁ ∈ K →
          ∀ (t : G), t ∈ T → ∀ (k₂ : G), k₂ ∈ K →
            ‖(φ : Module.Dual ℂ π) (π.representation (k₁ * τ d * t * k₂) v)‖ ≤
              C * ∏ i, a i ^ d i) :
    ∀ (φ : SmoothDual π.representation) (v : π),
      MemLp (c.coefficientNorm φ v) (ENNReal.ofReal (2 * t)) μ := by
  classical
  obtain ⟨D, hD, hvol⟩ := hvol
  let qcell : (I → ℕ) → G → Set (G ⧸ Subgroup.center G) := fun d t =>
    (QuotientGroup.mk : G → G ⧸ Subgroup.center G) ''
      DoubleCoset.doubleCoset (τ d * t) K K
  let cell : (I → ℕ) → Set (G ⧸ Subgroup.center G) := fun d => ⋃ t ∈ T, qcell d t
  have hcovers : (⋃ d, cell d) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro q
    induction q using Quotient.inductionOn with
    | h g =>
      obtain ⟨d, k₁, hk₁, t, ht, k₂, hk₂, z, hz, rfl⟩ := hcover g
      apply Set.mem_iUnion.mpr
      refine ⟨d, Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨ht, ?_⟩⟩⟩
      refine ⟨k₁ * τ d * t * k₂, ?_, ?_⟩
      · exact DoubleCoset.mem_doubleCoset.mpr
          ⟨k₁, hk₁, k₂, hk₂, by simp only [mul_assoc]⟩
      · change (QuotientGroup.mk (k₁ * τ d * t * k₂) : G ⧸ Subgroup.center G) =
          QuotientGroup.mk (k₁ * τ d * t * k₂ * z)
        simp only [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff z).mpr hz, mul_one]
  have hvols (d : I → ℕ) :
      μ (cell d) ≤ ENNReal.ofReal (((hT.toFinset.card : ℝ) * D) * ∏ i, w i ^ d i) := by
    calc
      _ ≤ ∑ t ∈ hT.toFinset, μ (qcell d t) := by
        simpa only [Set.Finite.mem_toFinset] using
          (measure_biUnion_finset_le (μ := μ) hT.toFinset (qcell d))
      _ ≤ ∑ _t ∈ hT.toFinset, ENNReal.ofReal (D * ∏ i, w i ^ d i) :=
        Finset.sum_le_sum fun t ht => hvol d t (hT.mem_toFinset.mp ht)
      _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        simp
  intro φ v
  obtain ⟨a, ha, C, hC, hbound⟩ := hcoeff φ v
  have hf := c.aestronglyMeasurable_coefficientNorm φ v (π.isSmooth v) μ
  have ht0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr ht).ne'
  rw [← memLp_norm_rpow_iff hf ht0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ht.le,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.mul_div_cancel_right ht0
      ENNReal.ofReal_ne_top, ENNReal.ofReal_ofNat]
  have har (i : I) : (a i ^ t) ^ 2 * w i < 1 := by
    have hi := Real.rpow_lt_rpow (mul_nonneg (sq_nonneg _)
      (Real.rpow_nonneg (hw i) _)) (ha i).2 ht
    rwa [Real.mul_rpow (sq_nonneg _) (Real.rpow_nonneg (hw i) _),
      Real.rpow_inv_rpow (hw i) ht.ne', Real.one_rpow, ← Real.rpow_pow_comm (ha i).1] at hi
  apply finiteLatticeCellL2 (G ⧸ Subgroup.center G) I μ _ (hf.norm.aemeasurable.pow_const t).aestronglyMeasurable
    cell hcovers (C ^ t) ((hT.toFinset.card : ℝ) * D) (Real.rpow_nonneg hC t)
    (mul_nonneg (Nat.cast_nonneg _) hD) (fun i => a i ^ t) w
    (fun i => Real.rpow_nonneg (ha i).1 _) hw har 0
  · intro d q hq
    obtain ⟨b, hq⟩ := Set.mem_iUnion.mp hq
    obtain ⟨hb, g, hg, rfl⟩ := Set.mem_iUnion.mp hq
    obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), c.coefficientNorm_mk,
      norm_norm, pow_zero, mul_one]
    have he : (∏ i, (a i ^ t) ^ d i) = (∏ i, a i ^ d i) ^ t := by
      rw [← Real.finsetProd_rpow _ _ (fun i _ => pow_nonneg (ha i).1 (d i))]
      exact Finset.prod_congr rfl fun i _ => Real.rpow_pow_comm (ha i).1 _ _
    rw [he, ← Real.mul_rpow hC (Finset.prod_nonneg fun i _ => pow_nonneg (ha i).1 _)]
    apply Real.rpow_le_rpow (norm_nonneg _) _ ht.le
    change ‖(φ : Module.Dual ℂ π) (π.representation (k₁ * (τ d * b) * k₂) v)‖ ≤ _
    simpa only [mul_assoc] using hbound d k₁ hk₁ b hb k₂ hk₂
  · exact hvols

end KazhdanPatterson

end Langlands
