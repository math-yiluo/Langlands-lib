import Langlands.Analysis.HolomorphicLinearContinuation
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexRankOneRowIntegral
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexRankOneRowVectors
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactParameterTransport
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviLanding
import Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonAdjacentEvaluation

/-! # Continuation of the complex rank-one swap on compact row vectors -/

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean BlockShape
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open ComplexUnitary (chartCompact swapRadial)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "τ" => (Equiv.swap (0 : Fin 2) (1 : Fin 2))
local notation "U₂" => Matrix.unitaryGroup (Fin 2) ℂ

variable {π : Blocks ℂ (singletons 2)}

/-- The difference of the two inducing exponents after the spectral twists. -/
def complexRankOneDifference (d : Fin 2 → ComplexCharacterData) (s : Fin 2 → ℂ) : ℂ :=
  s 0 - s 1 + (d 0).exponent - (d 1).exponent

/-- The sign on the selected row to the power `m` for the signed Weyl representative. -/
def complexRankOneRowSign (m : ℕ) (r : Fin 2) : ℂ :=
  if r = 0 then (-1 : ℂ) ^ m else 1

private theorem blockU_full (k : U₂) : ComplexBlock.blockU (n := 2) 0 (by decide) k = k := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  have hpos (a : Fin 2) : ComplexBlock.pos (n := 2) 0 (by decide) a = a := by
    apply Fin.ext
    rw [ComplexBlock.pos_val, Nat.zero_add]
  change ComplexBlock.blockMat (n := 2) 0 (by decide) (k : Matrix (Fin 2) (Fin 2) ℂ) i j =
    (k : Matrix (Fin 2) (Fin 2) ℂ) i j
  have h := ComplexBlock.blockMat_apply_pos (n := 2) 0 (by decide)
    (k : Matrix (Fin 2) (Fin 2) ℂ) i j
  rw [hpos, hpos] at h
  exact h

private theorem integral_adjacentSwap_eq_signedChart (μ : Measure ℂ)
    (f : GeneralLinear 2 ℂ → ℂ) (g : GeneralLinear 2 ℂ) :
    (∫ x, adjacentSwapIntegrand ℂ 0 1 f g x ∂(Measure.pi fun _ => μ)) =
      ∫ z, f (adjacentSignedChart ℂ 0 1 (by decide) z * g) ∂μ := by
  have h01 : (1 : Fin 2).val = (0 : Fin 2).val + 1 := rfl
  let := adjacentSwapCoordinatesUnique h01
  let e := MeasurableEquiv.funUnique (InversionCoordinates (singletons 2) τ) ℂ
  have he : MeasurePreserving e (Measure.pi fun _ => μ) μ :=
    measurePreserving_adjacentSwapCoordinate ℂ h01 μ
  have hfun : adjacentSwapIntegrand ℂ 0 1 f g =
      (fun z => f (adjacentSignedChart ℂ 0 1 (by decide) z * g)) ∘ e := by
    funext x
    rw [adjacentSwapIntegrand, inv_weyl_mul_inversionRadical_adjacent ℂ h01]
    rfl
  rw [hfun]
  exact he.integral_comp' (fun z : ℂ => f (adjacentSignedChart ℂ 0 1 (by decide) z * g))

set_option maxHeartbeats 600000 in
private theorem row_value_strict (μ : AdditiveHaarMeasure ℂ) (c : ℝ≥0)
    (hμ : μ.measure = c • volume) (d : Fin 2 → ComplexCharacterData)
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (complexSingletonChar d a g : ℂ) * v.val 1)
    {s : Fin 2 → ℂ} {A}
    (hA : IsIntertwiningIntegral (F := ℂ) (B := singletons 2) μ τ π s A)
    (hu : 0 < (complexRankOneDifference d s).re)
    (w : ℤ) (m : ℕ) (r : Fin 2) (f : inducedKFinite π s)
    (hf : ∀ k : U₂, f.val (Unitary.toUnits k) = complexRankOneRowPower w m r k)
    (k : U₂) :
    (A.val f).val (Unitary.toUnits k) =
      (c : ℂ) * ((Real.pi : ℂ) / (complexRankOneDifference d s + (m : ℂ) / 2)) *
        complexRankOneRowSign m r * complexRankOneRowPower w m (τ r) k := by
  let g : GeneralLinear 2 ℂ := Unitary.toUnits k
  let u := complexRankOneDifference d s
  let M : Matrix (Fin 2) (Fin 2) ℂ := k
  have hrow : (if r = 0 then -M 1 0 else M 0 0) ^ m =
      complexRankOneRowSign m r * M (τ r) 0 ^ m := by
    fin_cases r
    · change (if (0 : Fin 2) = 0 then -M 1 0 else M 0 0) ^ m =
        complexRankOneRowSign m 0 * M (τ 0) 0 ^ m
      rw [complexRankOneRowSign, ite_eq_left rfl, ite_eq_left rfl, Equiv.swap_apply_left, neg_pow]
    · change (if (1 : Fin 2) = 0 then -M 1 0 else M 0 0) ^ m =
        complexRankOneRowSign m 1 * M (τ 1) 0 ^ m
      rw [complexRankOneRowSign, ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
        ite_eq_right (by decide : (1 : Fin 2) ≠ 0), Equiv.swap_apply_right, one_mul]
  have hEval (z : ℂ) :
      f.val (adjacentSignedChart ℂ 0 1 (by decide) z * g) =
        M.det ^ w * (swapRadial u z * ((chartCompact z : Matrix (Fin 2) (Fin 2) ℂ) * M) r 0 ^ m) := by
    rw [eval_adjacentSignedChart_complex d hχ (i := (0 : Fin 2)) (j := 1) rfl (by decide)]
    change swapRadial u z *
      f.val (Unitary.toUnits (ComplexBlock.blockU (n := 2) 0 (by decide) (chartCompact z)) *
        Unitary.toUnits k) = _
    rw [blockU_full, ← (Unitary.toUnits (R := Matrix (Fin 2) (Fin 2) ℂ)).map_mul, hf]
    change swapRadial u z * (((chartCompact z : Matrix (Fin 2) (Fin 2) ℂ) * M).det ^ w *
      ((chartCompact z : Matrix (Fin 2) (Fin 2) ℂ) * M) r 0 ^ m) = _
    rw [Matrix.det_mul, ComplexUnitary.chartCompact_det, one_mul]
    exact mul_left_comm _ _ _
  calc
    _ = ∫ x, adjacentSwapIntegrand ℂ 0 1 f.val g x ∂(Measure.pi fun _ => μ.measure) :=
      (hA f g).2.symm
    _ = _ := by
      rw [integral_adjacentSwap_eq_signedChart, hμ, integral_smul_nnreal_measure,
        NNReal.smul_def, Complex.real_smul]
      simp_rw [hEval]
      rw [integral_const_mul, integral_swapRadial_mul_chartCompact_row_pow m hu, hrow]
      unfold complexRankOneRowPower
      change (c : ℂ) * (M.det ^ w * ((Real.pi : ℂ) / (u + (m : ℂ) / 2) *
        (complexRankOneRowSign m r * M (τ r) 0 ^ m))) =
        (c : ℂ) * ((Real.pi : ℂ) / (u + (m : ℂ) / 2)) *
          complexRankOneRowSign m r * (M.det ^ w * M (τ r) 0 ^ m)
      ring

/-- The continued numerator, multiplied by the effective affine root factor, acts on the
compact row vector by the signed opposite row with the rank-one integral constant. -/
def ComplexRankOneRowContinuationStatement : Prop :=
  ∀ (π : Blocks ℂ (singletons 2)) (d : Fin 2 → ComplexCharacterData)
    (μ : AdditiveHaarMeasure ℂ) (c : ℝ≥0), μ.measure = c • volume →
    (∀ a (v : (π a).KFinite) g, v.val g = (complexSingletonChar d a g : ℂ) * v.val 1) →
    ∀ (P : MeromorphicFamily π (permutedBlocks τ π) id (permutedParameter τ)),
      IsUnnormalizedPresentation μ τ π P →
      ∀ (w : ℤ) (m : ℕ) (r : Fin 2) (s : Fin 2 → ℂ) (f : inducedKFinite π s),
        (∀ k : U₂, f.val (Unitary.toUnits k) = complexRankOneRowPower w m r k) →
        ∀ k : U₂,
          (complexRankOneDifference d s + (m : ℂ) / 2) * ((P.num s).val f).val (Unitary.toUnits k) =
            P.den s * ((c : ℂ) * (Real.pi : ℂ) *
              complexRankOneRowSign m r * complexRankOneRowPower w m (τ r) k)

theorem complexRankOneRowContinuation : ComplexRankOneRowContinuationStatement := by
  intro π d μ c hμ hχ P hP w m r s f hf k
  obtain ⟨b, hb⟩ := hP
  let C := max b ((d 1).exponent.re - (d 0).exponent.re)
  let input (t : Fin 2 → ℂ) := changeExponents (singletons 2) π s t f
  let k₀ : unitaryCompact ℂ 2 := ⟨Unitary.toUnits k, k.2⟩
  let E (t : Fin 2 → ℂ) := P.chartNumerator t (compactRestriction f) k₀ 1
  let L (t : Fin 2 → ℂ) := complexRankOneDifference d t + (m : ℂ) / 2
  let v : ℂ := (c : ℂ) * (Real.pi : ℂ) *
    complexRankOneRowSign m r * complexRankOneRowPower w m (τ r) k
  have hinput (t : Fin 2 → ℂ) (x : U₂) :
      (input t).val (Unitary.toUnits x) = complexRankOneRowPower w m r x := by
    let x₀ : unitaryCompact ℂ 2 := ⟨Unitary.toUnits x, x.2⟩
    calc
      _ = compactRestriction (input t) x₀ 1 := apply_eq_compactRestriction_one (input t) x₀
      _ = compactRestriction f x₀ 1 := by simp only [input, compactRestriction_changeExponents]
      _ = f.val (Unitary.toUnits x) := (apply_eq_compactRestriction_one f x₀).symm
      _ = _ := hf x
  have hE (t : Fin 2 → ℂ) : ((P.num t).val (input t)).val (Unitary.toUnits k) = E t := by
    have hc : compactRestriction (input t) = compactRestriction f :=
      compactRestriction_changeExponents (singletons 2) π s t f
    calc
      _ = compactRestriction ((P.num t).val (input t)) k₀ 1 :=
        apply_eq_compactRestriction_one _ k₀
      _ = P.chartNumerator t (compactRestriction (input t)) k₀ 1 :=
        congrFun (congrFun (P.chart t (input t)) k₀) 1
      _ = E t := congrArg (fun φ => P.chartNumerator t φ k₀ 1) hc
  have hL : Differentiable ℂ L := by
    unfold L complexRankOneDifference
    fun_prop
  have hEd : Differentiable ℂ E := P.chartNumerator_differentiable (compactRestriction f) k₀ 1
  have hEq : (fun t => L t * E t) = fun t => P.den t * v := by
    apply Langlands.Analysis.eq_of_differentiable_eqOn_open (hL.mul hEd)
      (P.den_differentiable.mul_const v) (isOpen_inversionCone τ C) (inversionCone_nonempty τ C)
    intro t ht
    have ht' : ∀ ij ∈ permutationInversions 2 τ, C < (t ij.1 - t ij.2).re := ht
    have huv := ht' (0, 1) (mem_permutationInversions_adjacentPerm (i := (0 : Fin 2)) (j := 1) rfl)
    change C < (t 0 - t 1).re at huv
    have hu : 0 < (complexRankOneDifference d t).re := by
      have hgap := (le_max_right b ((d 1).exponent.re - (d 0).exponent.re)).trans_lt huv
      simp only [complexRankOneDifference, Complex.sub_re, Complex.add_re] at hgap ⊢
      linarith
    have hLne : L t ≠ 0 := by
      intro hz
      have hre := congrArg Complex.re hz
      simp only [L, Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re, Complex.zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    obtain ⟨hden, hI⟩ := hb t (fun ij hij => (le_max_left _ _).trans_lt (ht' ij hij))
    have hval := row_value_strict μ c hμ d hχ hI hu w m r (input t) (hinput t) k
    change (P.den t)⁻¹ * ((P.num t).val (input t)).val (Unitary.toUnits k) = _ at hval
    rw [hE] at hval
    change L t * E t = P.den t * v
    change P.den t ≠ 0 at hden
    calc
      L t * E t = L t * (P.den t * ((P.den t)⁻¹ * E t)) := by
        rw [← mul_assoc (P.den t), mul_inv_cancel₀ hden, one_mul]
      _ = P.den t * v := by
        rw [hval]
        change _ * (_ * (_ * ((Real.pi : ℂ) / L t) * _ * _)) = _
        dsimp only [v]
        field_simp
  have hs := congrFun hEq s
  change L s * E s = P.den s * v at hs
  rw [← hE] at hs
  simpa only [input, changeExponents_self_apply] using hs

end Langlands.NormalizedIntertwining.Archimedean
