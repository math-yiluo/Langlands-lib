import Langlands.BaseChange.RegularMatrixCentralizerAlgebraProof
import Langlands.Covering.KazhdanPatterson.KPStarSectionSelmerSupport
import Langlands.BaseChange.Norm

/-! # Integral conjugates at almost every place of a regular power -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Filter BaseChange JacquetLanglands KTheory Global _root_.Polynomial
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {r n : ℕ}
local notation "V" => KTheory.NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "G" => GeneralLinear r K
local notation "M" => Matrix (Fin r) (Fin r)

/-- Conjugate the image of a rational matrix at a place. -/
def kpTraceConjMatrix (w : V) (g : GeneralLinear r (F w)) : M K →+* M (F w) where
  toFun a := (g⁻¹).val * (algebraMap K (F w)).mapMatrix a * g.val
  map_zero' := by simp
  map_one' := by simp
  map_add' a b := by simp only [map_add, mul_add, add_mul]
  map_mul' a b := by
    rw [map_mul]
    simp only [mul_assoc, ← mul_assoc g.val (g⁻¹).val, Units.mul_inv, one_mul]

private theorem conj_scalar (w : V) (g : GeneralLinear r (F w)) (a : K) :
    kpTraceConjMatrix w g (algebraMap K (M K) a) = algebraMap K (M (F w)) a := by
  have he : (algebraMap K (F w)).mapMatrix (algebraMap K (M K) a) = algebraMap K (M (F w)) a :=
    Matrix.map_algebraMap a (algebraMap K (F w)) (map_zero _) rfl
  change (g⁻¹).val * _ * g.val = _
  rw [he, ← Algebra.commutes a (g⁻¹).val, mul_assoc, Units.inv_mul, mul_one]

private theorem integral_polynomial (a : M K) (P : K[X]) :
    ∀ᶠ w : V in cofinite, ∀ g : GeneralLinear r (F w),
      kpTraceConjMatrix w g a ∈ (O w).matrix → kpTraceConjMatrix w g (aeval a P) ∈ (O w).matrix := by
  induction P using _root_.Polynomial.induction_on with
  | C b =>
    filter_upwards [(kpNumberFieldAdeleDiagonal b).2] with w hw g _
    rw [aeval_C, conj_scalar]
    change algebraMap K (F w) b ∈ O w at hw
    intro i j
    change Matrix.diagonal (fun _ : Fin r => algebraMap K (F w) b) i j ∈ O w
    rw [Matrix.diagonal_apply]
    split
    · exact hw
    · exact (O w).zero_mem
  | add p q hp hq =>
    filter_upwards [hp, hq] with w hw hw' g hg
    rw [map_add, map_add]
    exact Subring.add_mem _ (hw g hg) (hw' g hg)
  | monomial d b ih =>
    filter_upwards [ih] with w hw g hg
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, map_mul]
    exact Subring.mul_mem _ (hw g hg) hg

private theorem integral_commuting {a b : G} (ha : IsRegularSemisimple a) (hc : Commute b a) :
    ∀ᶠ w : V in cofinite, ∀ g : GeneralLinear r (F w),
      kpTraceConjMatrix w g a.val ∈ (O w).matrix → kpTraceConjMatrix w g b.val ∈ (O w).matrix := by
  obtain ⟨z,hz⟩ := ((regularMatrixCentralizerAlgebra K r a.val ha).2.2.2 b.val).mpr
    (hc.map (Units.coeHom _))
  obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective z
  rw [charpolyRootEvaluation_mk] at hz
  rw [← hz]
  exact integral_polynomial _ _

/-- One finite exceptional set works for every conjugator. -/
theorem kpTrace_integral_pow_iff {x : G} (hx : IsRegularSemisimple (x ^ n)) :
    ∀ᶠ w : V in cofinite, ∀ g : GeneralLinear r (F w),
      (g⁻¹ * baseChange K (F w) r x * g) ^ n ∈ GeneralLinearGroup.integralSubgroup (Fin r) (O w) ↔
        g⁻¹ * baseChange K (F w) r x * g ∈ GeneralLinearGroup.integralSubgroup (Fin r) (O w) := by
  have hc := (Commute.refl x).pow_right n
  filter_upwards [integral_commuting hx hc, integral_commuting hx hc.inv_left] with w hw hw' g
  refine ⟨fun h => ?_, fun h => Subgroup.pow_mem _ h _⟩
  have hpow := conj_pow (a := g⁻¹) (b := baseChange K (F w) r x) (i := n)
  rw [inv_inv, ← map_pow] at hpow
  rw [hpow] at h
  have ha : kpTraceConjMatrix w g (x ^ n).val ∈ (O w).matrix := h.1
  refine ⟨hw g ha, ?_⟩
  change ((g⁻¹ * baseChange K (F w) r x * g)⁻¹).val ∈ (O w).matrix
  rw [mul_inv_rev, mul_inv_rev, inv_inv, ← map_inv, ← mul_assoc]
  exact hw' g ha

end Langlands.KazhdanPatterson
