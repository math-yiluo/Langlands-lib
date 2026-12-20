import Langlands.Covering.KazhdanPatterson.KPTraceSpinTrace

/-! # Even coordinate monomials and the spin trace pairing -/

noncomputable section
set_option maxHeartbeats 400000
namespace Langlands.KazhdanPatterson
open CliffordAlgebra Finset
open Langlands.QuadraticForm
open Langlands.QuadraticForm.CliffordSpinLift

private noncomputable local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

variable (m : ℕ)
local notation "Q" => (realSpinForm m)
local notation "V" => (Fin m → ℝ)
local notation "A" => (CliffordAlgebra Q)
local notation "Spin" => (RealCliffordSpin m)
local notation "B" => (Pi.basisFun ℝ (Fin m))
local notation "E" => (cliffordOrthogonalBasis Q B)
local notation "e" => (fun i => ι Q (B i))

/-- Index set for the even coordinate monomials. -/
abbrev RealSpinIndex := {S : Finset (Fin m) // Even S.card}

instance : Nonempty (RealSpinIndex m) := ⟨∅, by simp⟩

private def basisVector (i : Fin m) : {x : V // Q x ≠ 0} :=
  ⟨B i, by rw [realSpinForm_basis]; exact one_ne_zero⟩

private theorem word_basis_unit (l : List (Fin m)) :
    (cliffordReflectionWord Q (l.map (basisVector m)) : A) = reverse (l.map e).prod := by
  induction l with
  | nil => simp [cliffordReflectionWord]
  | cons i l ih =>
    change (cliffordReflectionWord Q (l.map (basisVector m)) : A) *
      (cliffordVectorUnit Q (basisVector m i) : A) = _
    rw [ih, cliffordVectorUnit_val, List.map_cons, List.prod_cons, reverse.map_mul, reverse_ι]
    rfl

/-- The spin element with unit the reversal of the corresponding basis monomial. -/
def realSpinBasis (S : RealSpinIndex m) : Spin := by
  let l := S.val.sort.map (basisVector m)
  have hl : Even l.length := by simpa [l] using S.property
  let b := cliffordReflectionWord Q l
  refine ⟨⟨b, (reflectionWord Q l).toLinearEquiv⟩,
    involute_cliffordReflectionWord_of_even Q l hl, ?_, ?_, fun v => ?_⟩
  · rw [reverse_mul_cliffordReflectionWord]
    have hb (i : Fin m) : Q (basisVector m i) = 1 := realSpinForm_basis m i
    simp [l, Function.comp_def, hb]
  · apply Units.ext
    rw [LinearEquiv.coe_det, det_reflectionWord Q l, hl.neg_one_pow]
    rfl
  · apply (Units.mul_left_inj b⁻¹).mp
    change (b : A) * ι Q v * ↑b⁻¹ = (ι Q (reflectionWord Q l v) * (b : A)) * ↑b⁻¹
    rw [mul_assoc (ι Q (reflectionWord Q l v)), Units.mul_inv, mul_one]
    exact cliffordReflectionWord_conj_of_even Q l hl v

theorem realSpinBasis_unit (S : RealSpinIndex m) :
    (unit Q (realSpinBasis m S) : A) = reverse (E S.val) := by
  rw [cliffordOrthogonalBasis_apply Q B (realSpinForm_basis_orthogonal m)]
  exact word_basis_unit m S.val.sort

/-- The spin trace against a basis element extracts the matching coordinate. -/
theorem realSpinTrace_basis (S : RealSpinIndex m) (x : Spin) :
    realSpinTrace m (realSpinBasis m S * x) = (E).repr (unit Q x : A) S.val := by
  rw [realSpinTrace, map_mul, Units.val_mul, realSpinBasis_unit, realClifford_coord]

theorem realSpinUnit_odd (x : Spin) (S : Finset (Fin m)) (hS : ¬Even S.card) :
    (E).repr (unit Q x : A) S = 0 := by
  have he (T : Finset (Fin m)) : involute (E T) = ((-1 : ℝ) ^ T.card) • E T := by
    rw [cliffordOrthogonalBasis_apply Q B (realSpinForm_basis_orthogonal m)]
    simpa [Function.comp_def] using involute_prod_map_ι («Q» := Q) ((T.sort (· ≤ ·)).map B)
  have hc : (E).coord S (involute (unit Q x : A)) =
      ((-1 : ℝ) ^ S.card) * (E).coord S (unit Q x : A) := by
    conv_lhs => rw [← (E).sum_repr (unit Q x : A)]
    simp only [map_sum, map_smul, he]
    rw [Finset.sum_eq_single S]
    · simp [Module.Basis.coord_apply, mul_comm]
    · intro T _ hT
      simp [Module.Basis.coord_apply, Ne.symm hT]
    · simp
  rw [involute_unit, (Nat.not_even_iff_odd.mp hS).neg_one_pow, neg_one_mul] at hc
  exact eq_zero_of_neg_eq hc.symm

/-- Inserting all even monomials between two normalized traces gives one
normalized trace of the product. -/
theorem sum_realSpinTrace_basis (x y : Spin) :
    (∑ S : RealSpinIndex m, realSpinTrace m (x * realSpinBasis m S) *
      realSpinTrace m ((realSpinBasis m S)⁻¹ * y)) = realSpinTrace m (x * y) := by
  have he (S : RealSpinIndex m) : realSpinTrace m ((realSpinBasis m S)⁻¹ * y) =
      realSpinTrace m (realSpinBasis m S * y⁻¹) := by
    rw [← realSpinTrace_inv, mul_inv_rev, inv_inv, realSpinTrace_mul_comm]
  simp only [he, realSpinTrace_mul_comm m x (realSpinBasis m _), realSpinTrace_basis]
  let f := fun S : Finset (Fin m) => (E).repr (unit Q x : A) S * (E).repr (unit Q y⁻¹ : A) S
  have ho : (∑ S : {T : Finset (Fin m) // ¬Even T.card}, f S.val) = 0 :=
    Finset.sum_eq_zero fun S _ => by simp [f, realSpinUnit_odd m x S.val S.property]
  have h := Fintype.sum_subtype_add_sum_subtype (fun S : Finset (Fin m) => Even S.card) f
  rw [ho, add_zero] at h
  refine h.trans ?_
  rw [show (∑ S, f S) = realCliffordScalar m (reverse (unit Q x : A) * (unit Q y⁻¹ : A))
    from (realCliffordScalar_pair m _ _).symm, realSpinUnit_reverse]
  rw [← map_inv, ← Units.val_mul, ← map_mul, ← mul_inv_rev]
  exact (realSpinTrace_inv m (y * x)).trans (realSpinTrace_mul_comm m y x)

end Langlands.KazhdanPatterson
