import Langlands.Representation.RealReductive.CartanConjugationSections
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Normalized smooth weights at a regular Cartan element -/

noncomputable section

open Langlands.LinearLieGroup MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {h : LieSubalgebra ℝ R.lieAlgebra}

/-- At a regular Cartan element there are smooth nonnegative ambient weights with compact
regular Cartan support, unit discriminant-weighted mass, and shrinking Cartan support. -/
theorem exists_cartanOrbitalApproximateIdentity {t : R.cartanSubgroup h} (ht : R.IsRegular (t : G))
    [MeasurableSpace (R.cartanSubgroup h)] [BorelSpace (R.cartanSubgroup h)]
    (μ : Measure (R.cartanSubgroup h)) [μ.IsHaarMeasure] :
    ∃ b : ℕ → A → ℝ,
      (∀ n, ContDiff ℝ ∞ (b n)) ∧ (∀ n x, 0 ≤ b n x) ∧
      (∀ n, HasCompactSupport (fun s : R.cartanSubgroup h => b n (R.toUnits (s : G) : A))) ∧
      (∀ n, ∀ s ∈ tsupport (fun s : R.cartanSubgroup h => b n (R.toUnits (s : G) : A)),
        R.IsRegular (s : G)) ∧
      (∀ n, ∫ s : R.cartanSubgroup h, b n (R.toUnits (s : G) : A) * |R.weylDiscriminant (s : G)| ∂μ = 1) ∧
      (∀ U ∈ 𝓝 t, ∀ᶠ n in atTop,
        tsupport (fun s : R.cartanSubgroup h => b n (R.toUnits (s : G) : A)) ⊆ U) := by
  let eU : R.cartanSubgroup h → Aˣ := fun s => R.toUnits (s : G)
  let e : R.cartanSubgroup h → A := fun s => (eU s : A)
  have heU : IsClosedEmbedding eU :=
    R.isClosedEmbedding_zeroGroupToUnits.comp (R.isClosed_cartanSubgroup h).isClosedEmbedding_subtypeVal
  have he : IsEmbedding e := Units.isOpenEmbedding_val.isEmbedding.comp heU.isEmbedding
  have hreg : {s : R.cartanSubgroup h | R.IsRegular (s : G)} ∈ 𝓝 t :=
    (R.isOpen_regularZeroGroup.preimage continuous_subtype_val).mem_nhds ht
  rw [he.isInducing.nhds_eq_comap] at hreg
  obtain ⟨V, hV, hVreg⟩ := Filter.mem_comap.mp hreg
  have hunit : range (Units.val : Aˣ → A) ∈ 𝓝 (e t) :=
    Units.isOpenEmbedding_val.isOpen_range.mem_nhds ⟨eU t, rfl⟩
  obtain ⟨ρ, hρ, hρV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hV hunit)
  let r : ℕ → ℝ := fun n => ρ * (1 / ((n : ℝ) + 1))
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hrle (n : ℕ) : r n ≤ ρ := by
    change ρ * (1 / ((n : ℝ) + 1)) ≤ ρ
    exact mul_le_of_le_one_right hρ.le ((div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg n)))
  have hrt : Tendsto r atTop (𝓝 0) := by
    simpa only [r, mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ρ
  let f (n : ℕ) : ContDiffBump (e t) :=
    ⟨r n / 2, r n, by positivity, by linarith [hr n]⟩
  have hfs (n : ℕ) : tsupport (fun s => f n (e s)) ⊆ e ⁻¹' Metric.closedBall (e t) (r n) := by
    apply closure_minimal _ (Metric.isClosed_closedBall.preimage he.continuous)
    change Function.support ((f n : A → ℝ) ∘ e) ⊆ _
    rw [Function.support_comp_eq_preimage, (f n).support_eq]
    exact preimage_mono Metric.ball_subset_closedBall
  have hcompact (n : ℕ) : IsCompact (e ⁻¹' Metric.closedBall (e t) (r n)) :=
    heU.isCompact_preimage (Units.isOpenEmbedding_val.isEmbedding.isInducing.isCompact_preimage'
      (isCompact_closedBall _ _) ((Metric.closedBall_subset_closedBall (hrle n)).trans
        (hρV.trans inter_subset_right)))
  let d : R.cartanSubgroup h → ℝ := fun s => |R.weylDiscriminant (s : G)|
  have hd : Continuous d := R.continuous_weylDiscriminant.abs.comp
    (continuous_subtype_val.comp continuous_subtype_val)
  let m (n : ℕ) : ℝ := ∫ s, f n (e s) * d s ∂μ
  have hm (n : ℕ) : 0 < m n := by
    have hfc : HasCompactSupport (fun s => f n (e s)) :=
      (hcompact n).of_isClosed_subset (isClosed_tsupport _) (hfs n)
    have hcont : Continuous fun s => f n (e s) * d s :=
      ((f n).contDiff (n := ⊤)).continuous.comp he.continuous |>.mul hd
    apply hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := t) hfc.mul_right
      (fun s => mul_nonneg (f n).nonneg (abs_nonneg _))
    rw [(f n).one_of_mem_closedBall (Metric.mem_closedBall_self (f n).rIn_pos.le), one_mul]
    exact abs_ne_zero.mpr ht
  have hs (n : ℕ) :
      tsupport (fun s => f n (e s) / m n) ⊆ e ⁻¹' Metric.closedBall (e t) (r n) := by
    apply Subset.trans _ (hfs n)
    apply closure_mono
    exact (Function.support_subset_iff'.mpr fun s hs => by
      rw [Function.notMem_support.mp hs, zero_div])
  refine ⟨fun n x => f n x / m n, fun n => (f n).contDiff.div_const _, ?_, ?_, ?_, ?_, ?_⟩
  · intro n x
    exact div_nonneg (f n).nonneg (hm n).le
  · intro n
    exact (hcompact n).of_isClosed_subset (isClosed_tsupport _) (hs n)
  · intro n s hs'
    exact hVreg ((hρV ((Metric.closedBall_subset_closedBall (hrle n)) (hs n hs'))).1)
  · intro n
    change (∫ s, f n (e s) / m n * d s ∂μ) = 1
    simp_rw [div_mul_eq_mul_div, integral_div]
    change m n / m n = 1
    exact div_self (hm n).ne'
  · intro U hU
    rw [he.isInducing.nhds_eq_comap] at hU
    obtain ⟨W, hW, hWU⟩ := Filter.mem_comap.mp hU
    filter_upwards [hrt.eventually (eventually_closedBall_subset hW)] with n hn
    exact (hs n).trans ((preimage_mono hn).trans hWU)

end Langlands.RealReductive.RealReductiveGroup
