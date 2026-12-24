import Langlands.Endoscopy.Weighted.DiagonalTraceRoot
import Langlands.Endoscopy.Weighted.DiagonalJetBound

/-! # Equivariant variations vanishing on both marked fibres -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil
open Ngo InvariantCoordinates

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} (P : DiagonalPencil k K n) {ι : Type*} (b : Module.Basis ι k K)
    (N m : ℕ)

/-- Multiply the traced power by the required parameter power and homogenize. -/
def rootPair (i : ι) (j : Fin n) : P.Pair :=
  (P.parameter true ^ N * P.traceRoot true b i j.val,
    P.traceRoot false b i j.val * P.parameter false ^ (m - (N + j.val)))

theorem rootPair_mem (hm : N + n ≤ m) (i : ι) (j : Fin n) :
    P.rootPair b N m i j ∈ P.boundedSections m := by
  have h := ((Piece.first.pow N).mul (P.traceRoot_piece true b false i j.val))
  rw [one_mul, one_pow, one_mul] at h
  have he := h.pad (m - (N + j.val))
  rw [Nat.add_sub_of_le (by omega : N + j.val ≤ m)] at he
  change P.Piece true false m (P.rootPair b N m i j).1.val (P.rootPair b N m i j).2.val
  simp only [rootPair, Subalgebra.coe_mul, Subalgebra.coe_pow, parameter_val]
  exact he

variable [NeZero n]

theorem rootPair_jet {d : ℕ} (hd : d ≤ N) (hm : N + n ≤ m) (i : ι) (j : Fin n) :
    P.jetPair d 1 (P.rootPair b N m i j) = 0 := by
  apply P.supported_jetPair
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ hd) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega : 1 ≤ m - (N + j.val))) _

variable {ρ U V : Type*} [AddCommGroup U] [AddCommGroup V] {D : RootDatum ρ U V}
    [Module.Free ℤ U] [Module.Finite ℤ U] (T : ToralGenerators k D)
    (δ : rootsOfUnity n K →* D.Aut) [Fintype (rootsOfUnity n K)]

local notation "I" => Fin (Module.finrank ℤ U)

/-- A column obtained by averaging an individual root pair in one generator. -/
def variation (a : I × ι × Fin n) : I → P.Pair :=
  average T δ P.onPair (Pi.single a.1 (P.rootPair b N (m * T.degree a.1) a.2.1 a.2.2))

omit [NeZero n] in
theorem variation_compatible (h : LinearAction T δ) (a : I × ι × Fin n) :
    Compatible T δ P.onPair (P.variation b N m T δ a) := h.compatible_average _ _

omit [NeZero n] in
theorem variation_apply (a : I × ι × Fin n) (l : I) :
    P.variation b N m T δ a l = (Fintype.card (rootsOfUnity n K) : k)⁻¹ •
      ∑ ξ, matrix T δ ξ l a.1 • P.onPair ξ⁻¹ (P.rootPair b N (m * T.degree a.1) a.2.1 a.2.2) := by
  simp [variation, average, Pi.single_apply, smul_ite]

omit [NeZero n] in
theorem variation_mem (hm : N + n ≤ m) (a : I × ι × Fin n) (l : I) :
    P.variation b N m T δ a l ∈ P.boundedSections (m * T.degree l) := by
  rw [variation_apply]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro ξ _
  by_cases he : T.degree a.1 = T.degree l
  · rw [he]
    exact Submodule.smul_mem _ _ (P.onPair_bounded _ (P.rootPair_mem b N _
      (hm.trans (Nat.le_mul_of_pos_right m (T.positive l))) _ _))
  · rw [matrix_zero T δ ξ he, zero_smul]
    exact Submodule.zero_mem _

theorem variation_jet {d : ℕ} (hd : d ≤ N) (hm : N + n ≤ m) (a : I × ι × Fin n) (l : I) :
    P.jetPair d 1 (P.variation b N m T δ a l) = 0 := by
  have hg := P.rootPair_jet b N _ hd (hm.trans (Nat.le_mul_of_pos_right m (T.positive a.1)))
    a.2.1 a.2.2
  simp only [variation_apply, map_smul, map_sum, jetPair_deck, hg, map_zero, smul_zero,
    Finset.sum_const_zero]

omit [NeZero n] in
theorem variation_fst (a : I × ι × Fin n) (l : I) :
    (P.variation b N m T δ a l).1 = P.parameter true ^ N *
      ((Fintype.card (rootsOfUnity n K) : k)⁻¹ • ∑ ξ, matrix T δ ξ l a.1 •
        P.rationalDeck true ξ⁻¹ (P.traceRoot true b a.2.1 a.2.2.val)) := by
  simp only [variation_apply, Prod.smul_fst, Prod.fst_sum, onPair_apply, rootPair, map_mul,
    map_pow, rationalDeck_parameter, mul_smul_comm, Finset.mul_sum]

omit [NeZero n] in
theorem variation_fst_succ (a : I × ι × Fin n) (l : I) :
    (P.variation b (N+1) m T δ a l).1 = P.parameter true * (P.variation b N m T δ a l).1 := by
  rw [variation_fst, variation_fst, pow_succ', mul_assoc]

variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (f : P.Patch true →ₐ[K] Ω)

omit [NeZero n] in
theorem eval_variation (a : I × ι × Fin n) (l : I) :
    f (P.variation b N m T δ a l).1.val = f ((P.chart true).t n) ^ N *
      algebraMap k Ω (Fintype.card (rootsOfUnity n K) : k)⁻¹ *
        ∑ ξ, algebraMap k Ω (matrix T δ ξ l a.1) *
          f (P.scale true ξ⁻¹ (P.traceRoot true b a.2.1 a.2.2.val).val) := by
  let g := ((f.restrictScalars k).comp (P.rationalPatch true).val)
  change g (P.variation b N m T δ a l).1 = _
  rw [variation_fst, map_mul, map_pow, map_smul, map_sum]
  simp only [map_smul]
  simp only [Algebra.smul_def, mul_assoc]
  rfl

variable [Fintype ι]

/-- At any geometric point with nonzero parameter, the variation rows are independent. -/
theorem variation_independent (hd : 1 < Module.finrank k K) (ht : f ((P.chart true).t n) ≠ 0) :
    LinearIndependent Ω (fun l : I => fun a => f (P.variation b N m T δ a l).1.val) := by
  rw [Fintype.linearIndependent_iff]
  intro w hw l
  let c (ξ : rootsOfUnity n K) := ∑ p, w p * algebraMap k Ω (matrix T δ ξ p l)
  have he : c 1 = w l := by
    simp [c, matrix_one, Matrix.one_apply]
  rw [← he]
  apply P.traceRoot_separates true b f hd
  intro i j
  have h := congrFun hw (l, i, j)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, eval_variation] at h
  let q := f ((P.chart true).t n) ^ N * algebraMap k Ω (Fintype.card (rootsOfUnity n K) : k)⁻¹
  have hq : q ≠ 0 := by
    have hu := P.deck_card_unit
    rw [Nat.card_eq_fintype_card] at hu
    exact mul_ne_zero (pow_ne_zero _ ht) ((map_ne_zero_iff _ (algebraMap k Ω).injective).mpr
      (inv_ne_zero hu.ne_zero))
  change ∑ p, w p * (q * ∑ ξ, algebraMap k Ω (matrix T δ ξ p l) *
    f (P.scale true ξ⁻¹ (P.traceRoot true b i j.val).val)) = 0 at h
  simp_rw [mul_left_comm (w _) q] at h
  rw [← Finset.mul_sum] at h
  have hz := (mul_eq_zero.mp h).resolve_left hq
  simp only [c, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simpa only [Finset.mul_sum] using hz

end Langlands.Endoscopy.Weighted.DiagonalPencil
