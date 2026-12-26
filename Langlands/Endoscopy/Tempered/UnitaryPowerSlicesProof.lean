import Langlands.Endoscopy.Tempered.UnitaryPowerSlicesStatement
import Langlands.Endoscopy.Tempered.MatrixPowerSlicesProof
import Langlands.Endoscopy.Tempered.NilpotentPowersProof
import Langlands.Endoscopy.Tempered.UnitaryNilConvergenceProof
import Langlands.Endoscopy.Generic.UnitaryRegularRankProof

/-! # The twisted power basis and the unitary slice calculation -/

noncomputable section
namespace Langlands.Endoscopy.UnitaryRegular
open _root_.Matrix Generic QuasiSplitUnitary Tempered Tempered.TraceCartan Module
open scoped _root_.Matrix Matrix.Norms.Elementwise

namespace PowerSlices
open Generic.UnitaryLowerRank
variable {F : Type} [Field F] {a : Fˣ} [Fact (¬ IsSquare (a : F))] {n : ℕ}

private theorem weight_ne_zero (a : Fˣ) (j : ℕ) : unitaryPowerWeight a j ≠ 0 := by
  unfold unitaryPowerWeight
  split
  · intro h
    have h' := congrArg QuadraticAlgebra.im h
    exact one_ne_zero h'
  · exact one_ne_zero

private theorem mem (x : lieSpace a n) (j : ℕ) :
    unitaryPowerWeight a j • x.val ^ j ∈ lieSpace a n := by
  have hx : x.valᴴ * J a n = -(J a n * x.val) := eq_neg_of_add_eq_zero_left x.property
  have he (k : ℕ) : x.valᴴ ^ k * J a n = J a n * (-x.val) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_assoc, hx, ← mul_neg, ← mul_assoc, ih, mul_assoc, ← pow_succ]
  change (unitaryPowerWeight a j • x.val ^ j)ᴴ * J a n + J a n * _ = 0
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_pow, Matrix.smul_mul, Matrix.mul_smul, he]
  by_cases hj : Even j
  · have hu : star (unitaryPowerWeight a j) = -unitaryPowerWeight a j := by
      rw [unitaryPowerWeight, ite_eq_left hj]
      ext <;> simp
    rw [hu, hj.neg_pow, neg_smul, neg_add_cancel]
  · rw [unitaryPowerWeight, ite_eq_right hj, star_one, (Nat.not_even_iff_odd.mp hj).neg_pow,
      mul_neg, smul_neg, neg_add_cancel]

private theorem frame [CharZero F] (x : lieSpace a n) (hx : ∀ l : ℕ, x.val ^ l = 0 ↔ n ≤ l) :
    let v := fun j : Fin n => unitaryPowerWeight a j.val • x.val ^ j.val
    LinearIndependent F v ∧
      ∀ z : lieSpace a n, Commute z.val x.val → z.val ∈ Submodule.span F (Set.range v) := by
  intro v
  cases n with
  | zero =>
    refine ⟨linearIndependent_empty_type, fun z _ => ?_⟩
    rw [Subsingleton.elim z.val 0]
    exact Submodule.zero_mem _
  | succ m =>
    have hz := (hx (m+1)).mpr le_rfl
    have hn : x.val ^ m ≠ 0 := fun h => (Nat.not_succ_le_self m) ((hx m).mp h)
    have hp := (nilpotentPowers x.val m hz hn).2.1
    let u : Fin (m+1) → (Extension a)ˣ := fun j => Units.mk0 _ (weight_ne_zero a j.val)
    have hvE : LinearIndependent (Extension a) v := hp.units_smul u
    have hv : LinearIndependent F v := hvE.restrict_scalars (by
      simpa only [Algebra.smul_def, mul_one] using (algebraMap F (Extension a)).injective)
    let Y := lieSpace a (m+1)
    let D := (LinearMap.mulLeft F x.val - LinearMap.mulRight F x.val).comp Y.subtype
    have hk : finrank F D.ker ≤ m+1 := by
      have h := UnitaryRegularRank.ker_le a _ x
      rw [NilpotentString.full x.val ⟨_, hz⟩ (by simpa using hn), Fintype.card_fin] at h
      exact h
    have hs : Submodule.span F (Set.range v) ≤ D.ker.map Y.subtype := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      refine ⟨⟨_, mem x j.val⟩, ?_, rfl⟩
      change x.val * v j - v j * x.val = 0
      unfold v
      rw [Matrix.mul_smul, Matrix.smul_mul, ← pow_succ, ← pow_succ', sub_self]
    have he := Submodule.eq_of_le_of_finrank_le hs (by
      rw [finrank_span_eq_card hv, Fintype.card_fin]
      exact (Submodule.finrank_map_le _ _).trans hk)
    refine ⟨hv, fun z h => ?_⟩
    rw [he]
    exact ⟨z, LinearMap.mem_ker.mpr (sub_eq_zero.mpr h.symm.eq), rfl⟩

private theorem degrees (n : ℕ) : (∑ j : Fin n, 2*j.val) = n*(n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.add_sub_cancel]
    cases n with
    | zero => simp
    | succ n => simp only [Nat.add_sub_cancel]; ring

end PowerSlices

set_option maxHeartbeats 1800000 in
theorem unitaryPowerSlices : UnitaryPowerSlicesStatement := by
  intro F _ _ _ _ _ a _ n
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_complete F
  let := LocalField.FiniteExtension.normedField F (Extension a)
  let := LocalField.FiniteExtension.normedAlgebra F (Extension a)
  let := LocalField.FiniteExtension.ultrametric F (Extension a)
  let := unitaryAdjoint a n
  obtain ⟨hlc, hsc, _, hcont, hcomm, _⟩ := unitaryAction F a n
  refine matrixPowerSlices (groupOf (conjugation a) n) (lieSpace a n) _ _ _ _ _
    (fun _ _ => rfl) ?_ (fun w j => PowerSlices.mem w j.val)
    (fun x y => NilConvergence.comm _ x.property _ y.property) PowerSlices.frame ?_
    (PowerSlices.degrees n)
  · intro y hy
    apply Subtype.ext
    refine NilConvergence.nondegenerate y.val y.property ?_
    intro z hz
    have h := hy ⟨z, hz⟩
    change (2 : F)⁻¹ * Algebra.trace F (Extension a) (trace (y.val * z)) = 0 at h
    change Algebra.trace F (Extension a) (trace (y.val * z)) / 2 = 0
    rwa [div_eq_inv_mul]
  · intro _ _ x hx s
    have hn : IsNilpotent x.val := ⟨_, (hx n).mpr le_rfl⟩
    obtain ⟨g, _, hg, _⟩ := (unitaryOrbit F a n x).2 hn s
    exact ⟨g, hg⟩

end Langlands.Endoscopy.UnitaryRegular
