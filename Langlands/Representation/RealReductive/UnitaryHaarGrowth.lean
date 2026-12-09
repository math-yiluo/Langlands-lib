import Langlands.Representation.RealReductive.UnitaryRegularOrbital
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Group.Measure

/-!
# Polynomial growth of unitary matrix balls

A closed matrix realization with a linear bound for inversion has polynomial
Haar volume growth in the matrix norm. A finite grid on the ambient algebra
covers a matrix ball by translates of a fixed compact identity neighborhood.
-/

open Function MeasureTheory MeasureTheory.Measure Set Topology
open Langlands.Shimura
open scoped BigOperators Classical ENNReal Matrix.Norms.Operator

namespace Langlands.RealReductive

noncomputable section

section MatrixGrowth

variable {H A : Type*} [Group H] [TopologicalSpace H] [MeasurableSpace H] [MeasurableMul H]
    [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]

/-- In a closed finite-dimensional normed algebra realization with
inversion bounded by a constant times the norm, the mass of matrix balls
is bounded by a polynomial in their radius. -/
theorem exists_measure_matrixBall_le_polynomial (f : H →* A) (hf : IsClosedEmbedding f)
    {C : ℝ} (hC : 1 ≤ C) (hInv : ∀ g, ‖f g⁻¹‖ ≤ C * ‖f g‖)
    (μ : Measure H) [IsMulLeftInvariant μ] [IsFiniteMeasureOnCompacts μ] :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ R : ℝ, 1 ≤ R →
      μ {g | ‖f g‖ ≤ R} ≤ B * ENNReal.ofReal R ^ (2 * Module.finrank ℝ A) := by
  let k := Module.finrank ℝ A
  let e : A ≃L[ℝ] (Fin k → ℝ) := (Module.finBasis ℝ A).equivFunL
  let α : ℝ := max 1 ‖e.toContinuousLinearMap‖
  let β : ℝ := max 1 ‖e.symm.toContinuousLinearMap‖
  let K : Set H := f ⁻¹' Metric.closedBall 1 1
  have hK : IsCompact K := hf.isCompact_preimage (isCompact_closedBall _ _)
  have hα : 1 ≤ α := le_max_left _ _
  have hβ : 1 ≤ β := le_max_left _ _
  let c : ℝ := C * β * α
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨μ K * ENNReal.ofReal (2 * c + 3) ^ k,
    ENNReal.mul_lt_top hK.measure_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top), ?_⟩
  intro R hR
  let t : ℝ := C * β * R
  have ht : 0 < t := by dsimp [t]; positivity
  let M : ℕ := ⌈c * R ^ 2⌉₊
  let I := ↥(Finset.Icc (-(M : ℤ)) M)
  let S : Set H := {g | ‖f g‖ ≤ R}
  have hcoord (g : S) (i : Fin k) : |t * e (f g) i| ≤ c * R ^ 2 := by
    have he : ‖e (f g)‖ ≤ α * R :=
      (e.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul (le_max_right _ _) g.2 (norm_nonneg _) (by positivity))
    rw [abs_mul, abs_of_pos ht]
    calc
      t * |e (f g) i| ≤ t * (α * R) := mul_le_mul_of_nonneg_left
        ((Real.norm_eq_abs _ ▸ norm_le_pi_norm (e (f g)) i).trans he) ht.le
      _ = c * R ^ 2 := by dsimp [t, c]; ring
  let cell (g : S) (i : Fin k) : I := ⟨⌊t * e (f g) i⌋, by
    have hl := (abs_le.mp (hcoord g i)).1
    have hu := (abs_le.mp (hcoord g i)).2
    have hm : c * R ^ 2 ≤ M := Nat.le_ceil _
    apply Finset.mem_Icc.mpr
    constructor
    · apply Int.le_floor.mpr
      push_cast
      linarith
    · apply Int.floor_le_iff.mpr
      push_cast
      linarith⟩
  have hcell (g h : S) (hb : cell g = cell h) : ‖f g - f h‖ ≤ β * (1 / t) := by
    have hcoord' (i : Fin k) : |e (f g) i - e (f h) i| ≤ 1 / t := by
      have hfloor : ⌊t * e (f g) i⌋ = ⌊t * e (f h) i⌋ :=
        congrArg (fun q : Fin k → I => (q i).val) hb
      have hcast : ((⌊t * e (f g) i⌋ : ℤ) : ℝ) = ((⌊t * e (f h) i⌋ : ℤ) : ℝ) := by
        exact_mod_cast hfloor
      have hdiff : |t * e (f g) i - t * e (f h) i| ≤ 1 := by
        apply abs_le.mpr
        constructor
        · linarith [Int.floor_le (t * e (f g) i), Int.lt_floor_add_one (t * e (f h) i)]
        · linarith [Int.floor_le (t * e (f h) i), Int.lt_floor_add_one (t * e (f g) i)]
      rw [← mul_sub, abs_mul, abs_of_pos ht] at hdiff
      exact (le_div_iff₀ ht).mpr (by simpa only [mul_comm] using hdiff)
    have he : ‖e (f g - f h)‖ ≤ 1 / t := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      simpa only [map_sub, Pi.sub_apply, Real.norm_eq_abs] using hcoord' i
    calc
      ‖f g - f h‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e (f g - f h)‖ := by
        simpa only [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] using
          e.symm.toContinuousLinearMap.le_opNorm (e (f g - f h))
      _ ≤ β * (1 / t) := mul_le_mul (le_max_right _ _) he (norm_nonneg _) (by positivity)
  let Cover (q : Fin k → I) : Set H :=
    if hq : ∃ g : S, cell g = q then (fun y => (Classical.choose hq).val⁻¹ * y) ⁻¹' K else ∅
  have hcover : S ⊆ ⋃ q, Cover q := by
    intro g hg
    let g' : S := ⟨g, hg⟩
    have hq : ∃ h : S, cell h = cell g' := ⟨g', rfl⟩
    refine mem_iUnion.mpr ⟨cell g', ?_⟩
    unfold Cover
    rw [dite_eq_left hq]
    let h := Classical.choose hq
    have hh := Classical.choose_spec hq
    have hinv : ‖f h.val⁻¹‖ ≤ C * R := (hInv h).trans (mul_le_mul_of_nonneg_left h.2 (by positivity))
    change dist (f (h.val⁻¹ * g)) 1 ≤ 1
    rw [dist_eq_norm, map_mul, ← show f h.val⁻¹ * f h.val = 1 by rw [← map_mul, inv_mul_cancel, map_one],
      ← mul_sub]
    calc
      ‖f h.val⁻¹ * (f g - f h.val)‖ ≤ (C * R) * (β * (1 / t)) :=
        (norm_mul_le _ _).trans (mul_le_mul hinv (hcell g' h hh.symm)
          (norm_nonneg _) (by positivity))
      _ = 1 := by dsimp [t]; field_simp
  have hCover (q : Fin k → I) : μ (Cover q) ≤ μ K := by
    unfold Cover
    split
    · rw [measure_preimage_mul]
    · simp
  have hI : Fintype.card I = 2 * M + 1 := by
    rw [Fintype.card_coe, Int.card_Icc]
    omega
  have hcard : Fintype.card (Fin k → I) = (2 * M + 1) ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin, hI]
  have hM : ((2 * M + 1 : ℕ) : ℝ) ≤ (2 * c + 3) * R ^ 2 := by
    have hm := Nat.ceil_lt_add_one (a := c * R ^ 2) (by positivity)
    have hR₂ : 1 ≤ R ^ 2 := one_le_pow₀ hR
    push_cast
    nlinarith
  have hcardₑ : (Fintype.card (Fin k → I) : ENNReal) ≤
      ENNReal.ofReal (2 * c + 3) ^ k * ENNReal.ofReal R ^ (2 * k) := by
    have h := ENNReal.ofReal_le_ofReal hM
    rw [ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)] at h
    rw [hcard, Nat.cast_pow, pow_mul, ← mul_pow]
    gcongr
  calc
    μ S ≤ μ (⋃ q, Cover q) := measure_mono hcover
    _ ≤ ∑ q, μ (Cover q) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ : Fin k → I, μ K := Finset.sum_le_sum fun q _ => hCover q
    _ = (Fintype.card (Fin k → I) : ENNReal) * μ K := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (ENNReal.ofReal (2 * c + 3) ^ k * ENNReal.ofReal R ^ (2 * k)) * μ K := by
      gcongr
    _ = _ := by ring

end MatrixGrowth

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "G" => productUnitaryGroup ι n p
local notation "A" => ProductMatrices ι n

open private unitaryMatrices_inv from Langlands.Representation.RealReductive.UnitaryRegularOrbital

/-- The unitary matrices viewed as a multiplicative map into their matrix algebra. -/
def unitaryMatricesHom : G →* A where
  toFun := unitaryMatrices ι n p
  map_one' := rfl
  map_mul' _ _ := rfl

/-- A closed subgroup of the product unitary group has polynomial Haar
volume growth in the ambient matrix norm. -/
theorem exists_measure_unitaryMatrixBall_le_polynomial (H : Subgroup G)
    (hH : IsClosed (H : Set G)) [MeasurableSpace H] [BorelSpace H] (μ : Measure H)
    [IsHaarMeasure μ] :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ R : ℝ, 1 ≤ R →
      μ {h : H | ‖unitaryMatrices ι n p h.val‖ ≤ R} ≤
        B * ENNReal.ofReal R ^ (2 * Module.finrank ℝ A) := by
  let f := (unitaryMatricesHom (ι := ι) (n := n) (p := p)).comp H.subtype
  have hf : IsClosedEmbedding f :=
    isClosedEmbedding_unitaryMatrices.comp hH.isClosedEmbedding_subtypeVal
  let L : A →L[ℝ] A := (productUnitaryInvolution ι n p).linear.toContinuousLinearMap
  obtain ⟨C, _, hC⟩ := L.bound
  apply exists_measure_matrixBall_le_polynomial f hf (le_max_left 1 C) ?_ μ
  intro h
  have he : f h⁻¹ = L (f h) := unitaryMatrices_inv h.val
  rw [he]
  exact (hC _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end

end Langlands.RealReductive
