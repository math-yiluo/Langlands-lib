import Langlands.AbelianScheme.RegularModel.PicardTorsionSequenceStatement
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-! # Exactness on Picard torsion from the vertical divisor sequence -/

open scoped BigOperators

namespace Langlands.AbelianScheme

namespace NumericalType

open Matrix

private theorem proportional_of_mulVec_eq_zero (T : NumericalType)
    {v : Fin T.n → ℤ} (hv : T.intersection.mulVec v = 0) :
    ∃ r : ℚ, ∀ i, (v i : ℚ) = r * (T.multiplicity i : ℚ) := by
  let m (i : Fin T.n) : ℚ := T.multiplicity i
  let r (i : Fin T.n) : ℚ := (v i : ℚ) / m i
  have hm (i : Fin T.n) : 0 < m i := by
    change 0 < (T.multiplicity i : ℚ)
    exact_mod_cast T.multiplicity_pos i
  have hratio (i : Fin T.n) : r i * m i = (v i : ℚ) :=
    div_mul_cancel₀ _ (hm i).ne'
  obtain ⟨k⟩ := T.connected.nonempty
  obtain ⟨i₀, _, hmax⟩ := Finset.exists_max_image Finset.univ r ⟨k, Finset.mem_univ _⟩
  have hle (i : Fin T.n) : r i ≤ r i₀ := hmax i (Finset.mem_univ _)
  have hneighbor {i j : Fin T.n} (hi : r i = r i₀)
      (hij : (intersectionGraph T.intersection T.symmetric).Adj i j) :
      r j = r i₀ := by
    have hv' : (∑ l, (T.intersection i l : ℚ) * (v l : ℚ)) = 0 := by
      have h : ∑ l, T.intersection i l * v l = 0 := congrFun hv i
      exact_mod_cast h
    have hm' : (∑ l, (T.intersection i l : ℚ) * m l) = 0 := by
      have h : ∑ l, T.intersection i l * T.multiplicity l = 0 :=
        congrFun T.mulVec_multiplicity i
      change (∑ l, (T.intersection i l : ℚ) * (T.multiplicity l : ℚ)) = 0
      exact_mod_cast h
    let c (l : Fin T.n) : ℚ := (T.intersection i l : ℚ) * m l * (r i - r l)
    have hsum : ∑ l, c l = 0 := by
      calc
        ∑ l, c l = ∑ l, (r i * ((T.intersection i l : ℚ) * m l) -
            (T.intersection i l : ℚ) * (v l : ℚ)) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [← hratio l]
          unfold c
          ring
        _ = 0 := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hm', hv', mul_zero, sub_zero]
    have hnonneg (l : Fin T.n) : 0 ≤ c l := by
      by_cases hil : i = l
      · subst l
        simp [c]
      · have ha : 0 ≤ (T.intersection i l : ℚ) := by
          exact_mod_cast T.offDiagonal_nonneg i l hil
        have hr : r l ≤ r i := hi ▸ hle l
        exact mul_nonneg (mul_nonneg ha (hm l).le) (sub_nonneg.mpr hr)
    have hc : c j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦ hnonneg l)).mp hsum j (Finset.mem_univ _)
    have ha : 0 < (T.intersection i j : ℚ) := by exact_mod_cast hij.2
    have hz : r i - r j = 0 :=
      (mul_eq_zero.mp hc).resolve_left (mul_pos ha (hm j)).ne'
    exact (sub_eq_zero.mp hz).symm.trans hi
  have hwalk {i j : Fin T.n} (p : (intersectionGraph T.intersection T.symmetric).Walk i j) :
      r i = r i₀ → r j = r i₀ := by
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun he ↦ ih (hneighbor he h)
  refine ⟨r i₀, fun j ↦ ?_⟩
  obtain ⟨w⟩ := T.connected i₀ j
  rw [← hratio j, hwalk w rfl]

/-- At multiplicity one, the integral kernel of the degree matrix consists of
integer multiples of the multiplicity vector. -/
theorem exists_zsmul_of_degreeMatrix_mulVec_eq_zero (T : NumericalType)
    {j : Fin T.n} (hj : T.multiplicity j = 1) {v : Fin T.n → ℤ}
    (hv : T.degreeMatrix.mulVec v = 0) : ∃ t : ℤ, v = t • T.multiplicity := by
  have hA : T.intersection.mulVec v = 0 := by
    funext i
    have hi : ∑ l, (T.intersection i l / T.constantDegree i) * v l = 0 := congrFun hv i
    change ∑ l, T.intersection i l * v l = 0
    calc
      ∑ l, T.intersection i l * v l =
          ∑ l, ((T.intersection i l / T.constantDegree i) * v l) * T.constantDegree i := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [mul_right_comm, Int.ediv_mul_cancel (T.constantDegree_dvd i l)]
      _ = 0 := by rw [← Finset.sum_mul, hi, zero_mul]
  obtain ⟨r, hr⟩ := proportional_of_mulVec_eq_zero T hA
  have hval : (v j : ℚ) = r := by simpa [hj] using hr j
  refine ⟨v j, funext fun i ↦ ?_⟩
  change v i = v j * T.multiplicity i
  exact_mod_cast (hr i).trans (congrArg (fun x : ℚ ↦ x * (T.multiplicity i : ℚ)) hval.symm)

end NumericalType

/-- The vertical divisor exact sequence and its multidegree identity imply exactness
on all torsion when the multiplicity vector has a coordinate equal to one. -/
theorem picardTorsionSequence_of_verticalDivisors
    (T : NumericalType) {j : Fin T.n} (hj : T.multiplicity j = 1)
    {P Q : Type*} [AddCommGroup P] [AddCommGroup Q]
    (vertical : (Fin T.n → ℤ) →+ P) (restrict : P →+ Q)
    (multidegree : P →+ (Fin T.n → ℤ))
    (hprincipal : vertical T.multiplicity = 0)
    (hexact : Function.Exact vertical restrict) (hsurj : Function.Surjective restrict)
    (hdegree : ∀ a, multidegree (vertical a) = T.degreeMatrix.mulVec a)
    (h : ℕ) (hh : 0 < h) :
    ∃ degree : Q →+ T.Pic,
      (∀ a, degree (restrict a) = Submodule.Quotient.mk (multidegree a)) ∧
      Function.Injective (mapAddTorsion h restrict) ∧
      Function.Exact (mapAddTorsion h restrict) (mapAddTorsion h degree) := by
  let D := LinearMap.range T.degreeMatrix.mulVecLin
  let q := (Submodule.mkQ D).toAddMonoidHom
  let δ := q.comp multidegree
  have hker : restrict.ker ≤ δ.ker := by
    intro p hp
    obtain ⟨a, rfl⟩ := (hexact p).mp hp
    change q (multidegree (vertical a)) = 0
    rw [hdegree]
    exact (Submodule.Quotient.mk_eq_zero (p := D)).mpr ⟨a, rfl⟩
  let degree := restrict.liftOfSurjective hsurj ⟨δ, hker⟩
  have hcomp (p : P) : degree (restrict p) = q (multidegree p) :=
    restrict.liftOfRightInverse_comp_apply (Function.surjInv hsurj)
      (Function.rightInverse_surjInv hsurj) ⟨δ, hker⟩ p
  have htrivial (p : P) (hp : restrict p = 0) (hp' : multidegree p = 0) : p = 0 := by
    obtain ⟨a, rfl⟩ := (hexact p).mp hp
    rw [hdegree] at hp'
    obtain ⟨t, rfl⟩ := T.exists_zsmul_of_degreeMatrix_mulVec_eq_zero hj hp'
    rw [map_zsmul, hprincipal, smul_zero]
  have hdegree_zero (p : AddSubgroup.torsionBy P (h : ℤ)) : multidegree p = 0 := by
    have hh' : (h : ℤ) ≠ 0 := by exact_mod_cast hh.ne'
    have hp : (h : ℤ) • p.val = 0 := p.2
    have hmul : (h : ℤ) • (multidegree p.val) = 0 := by
      rw [← map_zsmul, hp, map_zero]
    funext k
    have hk : (h : ℤ) * multidegree p.val k = 0 := congrFun hmul k
    exact (mul_eq_zero.mp hk).resolve_left hh'
  refine ⟨degree, hcomp, ?_, ?_⟩
  · intro p p' hp
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply htrivial
    · have hp' : restrict p.val = restrict p'.val := congrArg Subtype.val hp
      rw [map_sub, hp', sub_self]
    · rw [map_sub, hdegree_zero p, hdegree_zero p', sub_self]
  · intro y
    constructor
    · intro hy
      obtain ⟨p, hp⟩ := hsurj y.val
      have hy' : degree y.val = 0 := congrArg Subtype.val hy
      have hq : q (multidegree p) = 0 := by rw [← hcomp, hp, hy']
      obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero (p := D)).mp hq
      let p₀ := p - vertical a
      have ha' : multidegree (vertical a) = multidegree p := (hdegree a).trans ha
      have hr : restrict p₀ = y.val := by
        have hzero := (hexact (vertical a)).mpr ⟨a, rfl⟩
        simp [p₀, hp, hzero]
      have hδ : multidegree p₀ = 0 := by simp [p₀, ha']
      have ht : (h : ℤ) • p₀ = 0 :=
        htrivial _ (by rw [map_zsmul, hr]; exact y.2)
          (by rw [map_zsmul, hδ, smul_zero])
      exact ⟨⟨p₀, ht⟩, Subtype.ext hr⟩
    · rintro ⟨p, rfl⟩
      apply Subtype.ext
      change degree (restrict p.val) = 0
      rw [hcomp, hdegree_zero p, map_zero]

end Langlands.AbelianScheme
