import Langlands.BaseChange.Unitary.SimilitudeEllipticNormCriterion.HermitianProjections
import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.Blocks
import Langlands.BaseChange.Unitary.SimilitudeRegularClassDescription.AdjointFactors
import Langlands.Group.GL.BlockLeviPart
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # The Hermitian form in antidiagonal coordinates -/

noncomputable section

set_option autoImplicit false

open scoped Matrix IsMulCommutative
open Langlands.GeneralLinear Langlands.EpsilonHermitianForm

namespace Langlands.BaseChange.Unitary.SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

private def coefficientInvolution : _root_.RingInvo C.M :=
  Langlands.RingInvo.ofInvolutive C.unitary.coefficientConjugation.toRingHom
    (fun x => funext (C.unitary.c_involutive x))

@[simp] private theorem coefficientInvolution_conj (a : C.M) :
    Langlands.RingInvo.conj C.coefficientInvolution a = C.unitary.coefficientConjugation a :=
  rfl

private theorem coefficientConjugation_involutive (a : C.M) :
    C.unitary.coefficientConjugation (C.unitary.coefficientConjugation a) = a :=
  funext (C.unitary.c_involutive a)

private def adjointMatrix (A : Matrix (Fin n) (Fin n) C.M) : Matrix (Fin n) (Fin n) C.M :=
  C.unitary.matrixCoordinates.symm (C.adjoint (C.unitary.matrixCoordinates A))

private theorem adjointMatrix_apply (A : Matrix (Fin n) (Fin n) C.M) (i j : Fin n) :
    C.adjointMatrix A i j = C.unitary.coefficientConjugation (A j.rev i.rev) := by
  funext w
  exact C.adjoint_entry (C.unitary.matrixCoordinates A) w i j

private def unitarySimilitude (m : GeneralLinear n C.M)
    (hm : C.adjointMatrix m.val = m.inv) : C.G := by
  let b := Units.map C.unitary.matrixCoordinates.toMonoidHom m
  refine ⟨(b, 1), (C.adjoint.mem_similitudes_iff _).mpr ?_⟩
  change b.val * C.adjoint b.val = C.scalarMatrix (1 : S)
  have hb := congrArg C.unitary.matrixCoordinates hm
  change C.adjoint b.val = b.inv at hb
  rw [hb, map_one]
  exact b.val_inv

private theorem linearMatrix_unitarySimilitude (m : GeneralLinear n C.M)
    (hm : C.adjointMatrix m.val = m.inv) :
    C.linearMatrix (C.unitarySimilitude m hm) = m := by
  apply Units.ext
  unfold unitarySimilitude linearMatrix
  exact C.unitary.matrixCoordinates.symm_apply_apply m.val

local instance coefficientField [hM : Fact (IsField C.M)] : Field C.M := hM.out.toField

section Field

variable [Fact (IsField C.M)]

private def antidiagonalForm : EpsilonHermitianForm C.coefficientInvolution 1 (Fin n → C.M) where
  toFun x y := ∑ i, x i * C.unitary.coefficientConjugation (y i.rev)
  map_add_left' x y z := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul_left' a x y := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
  conj_swap' x y := by
    simp only [Units.val_one, Int.cast_one, one_mul, C.coefficientInvolution_conj,
      map_sum, map_mul, C.coefficientConjugation_involutive]
    rw [← Equiv.sum_comp Fin.revPerm (fun i => y i * C.unitary.coefficientConjugation (x i.rev))]
    apply Finset.sum_congr rfl
    intro i _
    change y i.rev * C.unitary.coefficientConjugation (x i.rev.rev) =
      C.unitary.coefficientConjugation (x i) * y i.rev
    rw [Fin.rev_rev, mul_comm]

private theorem antidiagonalForm_apply (x y : Fin n → C.M) :
    C.antidiagonalForm x y = ∑ i, x i * C.unitary.coefficientConjugation (y i.rev) := rfl

private theorem antidiagonalForm_nondegenerate : C.antidiagonalForm.Nondegenerate := by
  intro x hx
  funext i
  have hi := hx (Pi.single i.rev 1)
  rw [C.antidiagonalForm_apply, Fintype.sum_eq_single i] at hi
  · change x i = 0
    simpa only [Pi.single_eq_same, map_one, mul_one] using hi
  · intro j hj
    rw [Pi.single_eq_of_ne (show j.rev ≠ i.rev from fun h => hj (Fin.rev_injective h)),
      map_zero, mul_zero]

private theorem antidiagonalForm_adjoint (A : Matrix (Fin n) (Fin n) C.M) (x y : Fin n → C.M) :
    C.antidiagonalForm (Matrix.toLinAlgEquiv' A x) y =
      C.antidiagonalForm x (Matrix.toLinAlgEquiv' (C.adjointMatrix A) y) := by
  simp only [C.antidiagonalForm_apply, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec, dotProduct,
    map_sum, Finset.mul_sum, Finset.sum_mul, map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp Fin.revPerm
    (fun i => x j * (C.unitary.coefficientConjugation (C.adjointMatrix A j.rev i) *
      C.unitary.coefficientConjugation (y i)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (A i j * x j) * C.unitary.coefficientConjugation (y i.rev) =
    x j * (C.unitary.coefficientConjugation (C.adjointMatrix A j.rev i.rev) *
      C.unitary.coefficientConjugation (y i.rev))
  simp only [C.adjointMatrix_apply, Fin.rev_rev, C.coefficientConjugation_involutive]
  ac_rfl

private def isometrySimilitude (g : C.antidiagonalForm.isometryGroup) : C.G := by
  let t : Matrix (Fin n) (Fin n) C.M ≃ₐ[C.M] Module.End C.M (Fin n → C.M) :=
    Matrix.toLinAlgEquiv'
  let m := Units.map t.symm.toMonoidHom (LinearMap.GeneralLinearGroup.ofLinearEquiv g.val)
  refine C.unitarySimilitude m ?_
  apply t.injective
  apply LinearMap.ext
  intro y
  have hg : t m.val = (g.val : Module.End C.M (Fin n → C.M)) := t.apply_symm_apply _
  have hginv : t m.inv = (g.val.symm : Module.End C.M (Fin n → C.M)) := t.apply_symm_apply _
  apply C.antidiagonalForm_nondegenerate.ext_right
  intro x
  change C.antidiagonalForm x (t (C.adjointMatrix m.val) y) =
    C.antidiagonalForm x (t m.inv y)
  rw [← C.antidiagonalForm_adjoint m.val, hg, hginv]
  exact (congrArg (C.antidiagonalForm (g.val x)) (g.val.apply_symm_apply y)).symm.trans
    (C.antidiagonalForm.isometryGroup_apply g x (g.val.symm y))

private theorem toLin_linearMatrix_isometrySimilitude (g : C.antidiagonalForm.isometryGroup) :
    Matrix.toLinAlgEquiv' (C.linearMatrix (C.isometrySimilitude g)).val =
      (g.val : Module.End C.M (Fin n → C.M)) := by
  unfold isometrySimilitude
  rw [C.linearMatrix_unitarySimilitude]
  exact AlgEquiv.apply_symm_apply Matrix.toLinAlgEquiv' _

end Field

private theorem reverse_eq_of_size_palindrome (B : BlockShape n)
    (h : ∀ i, B.size i.rev = B.size i) : B.reverse = B := by
  cases B with
  | mk length size positive sum_eq =>
    change BlockShape.mk length (fun i => size i.rev) _ _ =
      BlockShape.mk length size positive sum_eq
    congr 1
    exact funext h

private theorem exists_oppositeBlockShape {k : ℕ} (hk : 0 < k) (hkn : 2 * k ≤ n) :
    ∃ (B : BlockShape n) (l : Fin B.length), 1 < B.length ∧ B.length ≤ 3 ∧
      l.val = 0 ∧ B.size l = k ∧ B.reverse = B := by
  by_cases hn : 2 * k = n
  · let B : BlockShape n :=
      { length := 2
        size := ![k, k]
        positive := by
          intro i
          fin_cases i <;> exact hk
        sum_eq := by simpa [Fin.sum_univ_two, two_mul] using hn }
    refine ⟨B, 0, Nat.one_lt_two, by change 2 ≤ 3; decide, rfl, rfl,
      reverse_eq_of_size_palindrome B ?_⟩
    intro i
    fin_cases i <;> rfl
  · let B : BlockShape n :=
      { length := 3
        size := ![k, n - 2 * k, k]
        positive := by
          intro i
          fin_cases i
          · exact hk
          · change 0 < n - 2 * k
            omega
          · exact hk
        sum_eq := by
          simp only [Fin.sum_univ_three]
          change k + (n - 2 * k) + k = n
          omega }
    refine ⟨B, 0, by change 1 < 3; decide, by change 3 ≤ 3; decide, rfl, rfl,
      reverse_eq_of_size_palindrome B ?_⟩
    intro i
    fin_cases i <;> rfl

private def projectionMask (B : BlockShape n) (l : Fin B.length) : Matrix (Fin n) (Fin n) C.M :=
  Matrix.diagonal fun i => if B.coordinateBlock i = l then 1 else 0

private theorem projectionMask_idempotent (B : BlockShape n) (l : Fin B.length) :
    IsIdempotentElem (C.projectionMask B l) := by
  unfold IsIdempotentElem projectionMask
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h : B.coordinateBlock i = l <;> simp [h]

private theorem projectionMask_mul_of_ne (B : BlockShape n) {l r : Fin B.length} (hlr : l ≠ r) :
    C.projectionMask B l * C.projectionMask B r = 0 := by
  unfold projectionMask
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
  congr 1
  funext i
  by_cases h : B.coordinateBlock i = l
  · simp [h, hlr]
  · simp [h]

private theorem coordinateBlock_rev (B : BlockShape n) (hB : B.reverse = B) (i : Fin n) :
    B.coordinateBlock i.rev = (B.coordinateBlock i).rev := by
  apply Fin.ext
  have hi := congrArg Fin.val (B.coordinateBlock_reverse_rev i)
  exact (congrArg (fun Q : BlockShape n => (Q.coordinateBlock i.rev).val) hB).symm.trans hi

private theorem adjointMatrix_projectionMask (B : BlockShape n) (hB : B.reverse = B)
    (l : Fin B.length) : C.adjointMatrix (C.projectionMask B l) = C.projectionMask B l.rev := by
  apply Matrix.ext
  intro i j
  rw [C.adjointMatrix_apply]
  unfold projectionMask
  by_cases h : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, coordinateBlock_rev B hB]
    have he : (B.coordinateBlock i).rev = l ↔ B.coordinateBlock i = l.rev := by
      rw [← Fin.rev_inj, Fin.rev_rev]
    by_cases hi : B.coordinateBlock i = l.rev <;> simp [he, hi]
  · rw [Matrix.diagonal_apply_ne _ h,
      Matrix.diagonal_apply_ne _ (fun hij => h (Fin.rev_injective hij).symm), map_zero]

private theorem entry_eq_zero_of_commute_mask (B : BlockShape n) (l : Fin B.length)
    {A : Matrix (Fin n) (Fin n) C.M} (hA : Commute (C.projectionMask B l) A) {i j : Fin n}
    (hij : ¬ (B.coordinateBlock i = l ↔ B.coordinateBlock j = l)) : A i j = 0 := by
  have h := congrArg (fun X : Matrix (Fin n) (Fin n) C.M => X i j) hA.eq
  by_cases hi : B.coordinateBlock i = l <;> by_cases hj : B.coordinateBlock j = l
  · exact (hij (by simp [hi, hj])).elim
  · simpa [projectionMask, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj] using h
  · simpa [projectionMask, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj] using h.symm
  · exact (hij (by simp [hi, hj])).elim

variable [Fact (IsField C.M)]

private theorem finrank_range_projectionMask (B : BlockShape n) (l : Fin B.length) :
    Module.finrank C.M (Matrix.toLinAlgEquiv' (C.projectionMask B l)).range = B.size l := by
  classical
  change (C.projectionMask B l).rank = _
  unfold projectionMask
  rw [Matrix.rank_diagonal]
  have h (i : Fin n) : (if B.coordinateBlock i = l then (1 : C.M) else 0) ≠ 0 ↔
      B.coordinateBlock i = l := by
    by_cases hi : B.coordinateBlock i = l <;> simp [hi]
  let e : Fin (B.size l) ≃ {i : Fin n // B.coordinateBlock i = l} :=
    Equiv.ofBijective (fun a => ⟨B.index l a, B.coordinateBlock_index l a⟩) (by
      constructor
      · intro a b hab
        exact (B.index l).injective (congrArg Subtype.val hab)
      · rintro ⟨i, hi⟩
        obtain ⟨⟨j, a⟩, rfl⟩ := B.indexEquiv.surjective i
        change B.coordinateBlock (B.index j a) = l at hi
        rw [B.coordinateBlock_index] at hi
        subst j
        exact ⟨a, rfl⟩)
  simpa only [Fintype.card_fin] using
    Fintype.card_congr ((Equiv.subtypeEquivRight h).trans e.symm)

private theorem coefficientIndex_nonempty : Nonempty C.unitary.W := by
  by_contra h
  exact (zero_ne_one : (0 : C.M) ≠ 1) (funext fun w => (h ⟨w⟩).elim)

private theorem two_ne_zero_coefficients : (2 : C.M) ≠ 0 := by
  obtain ⟨w⟩ := C.coefficientIndex_nonempty
  intro h
  have hw := congrArg (Pi.evalRingHom C.unitary.B w) h
  rw [map_ofNat, map_zero] at hw
  exact two_ne_zero hw

private def reversalSimilitude : C.G :=
  C.unitarySimilitude (permutation n C.M Fin.revPerm) (by
    change C.adjointMatrix (permutation n C.M Fin.revPerm).val =
      (permutation n C.M Fin.revPerm)⁻¹.val
    rw [permutation_inv, show (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = _ from Fin.revPerm_symm]
    apply Matrix.ext
    intro i j
    simp only [C.adjointMatrix_apply, permutation_entry, Fin.revPerm_apply, Fin.rev_rev]
    by_cases h : j.rev = i
    · simp [h]
    · simp [h, Ne.symm h])

private theorem standardLevi_constShape_ne_top (B : BlockShape n) (hB : B.reverse = B)
    {l : Fin B.length} (hlr : l ≠ l.rev) :
    C.standardLevi ⟨fun _ => B, fun _ => hB.symm⟩ ≠ ⊤ := by
  obtain ⟨w⟩ := C.coefficientIndex_nonempty
  let j := B.index l ⟨0, B.positive l⟩
  have hj : B.coordinateBlock j = l := B.coordinateBlock_index _ _
  have hi : B.coordinateBlock j.rev = l.rev := by
    rw [coordinateBlock_rev B hB, hj]
  intro htop
  have hm : C.reversalSimilitude ∈ C.standardLevi ⟨fun _ => B, fun _ => hB.symm⟩ :=
    htop ▸ Subgroup.mem_top _
  have hne : B.coordinateBlock j.rev ≠ B.coordinateBlock j := by
    rw [hi, hj]
    exact hlr.symm
  have hz := (C.mem_standardLevi_iff_offBlock_eq_zero _ _).mp hm w j.rev j hne
  change (C.linearMatrix C.reversalSimilitude).val j.rev j w = 0 at hz
  unfold reversalSimilitude at hz
  rw [C.linearMatrix_unitarySimilitude, permutation_entry, Fin.revPerm_apply,
    ite_eq_left rfl] at hz
  exact one_ne_zero hz

omit [Fact (IsField C.M)] in
private theorem commute_conj_of_intertwine {γ s : C.G} {X Y : Matrix (Fin n) (Fin n) C.M}
    (hX : Commute X (C.linearMatrix γ).val)
    (hXY : (C.linearMatrix s).val * X = Y * (C.linearMatrix s).val) :
    Commute Y (C.linearMatrix (MulAut.conj s γ)).val := by
  let m := C.linearMatrix s
  let Z := (C.linearMatrix γ).val
  let Z' := (C.linearMatrix (MulAut.conj s γ)).val
  have hZ : Z' * m.val = m.val * Z := by
    have h : MulAut.conj s γ * s = s * γ := by simp [MulAut.conj_apply, mul_assoc]
    simpa only [map_mul, Units.val_mul] using congrArg (fun g => (C.linearMatrix g).val) h
  show Y * Z' = Z' * Y
  apply m.isUnit.mul_right_cancel
  calc
    (Y * Z') * m.val = Y * (m.val * Z) := by rw [mul_assoc, hZ]
    _ = m.val * (X * Z) := by rw [← mul_assoc, ← hXY, mul_assoc]
    _ = m.val * (Z * X) := by rw [hX.eq]
    _ = (Z' * m.val) * X := by rw [hZ, mul_assoc]
    _ = (Z' * Y) * m.val := by rw [mul_assoc, hXY, ← mul_assoc]

/-- In the field case, an idempotent orthogonal to its adjoint in the regular algebra
gives a conjugate of the element in a proper standard Levi. -/
theorem not_isElliptic_of_orthogonal_idempotent {γ : C.G} (hγ : C.IsRegularSemisimple γ)
    {e : C.regularAlgebra γ} (he : IsIdempotentElem e) (hne : e ≠ 0)
    (hz : e * C.regularAdjoint hγ e = 0) : ¬ C.IsElliptic γ := by
  let : NeZero (2 : C.M) := ⟨C.two_ne_zero_coefficients⟩
  let t : Matrix (Fin n) (Fin n) C.M ≃ₐ[C.M] Module.End C.M (Fin n → C.M) :=
    Matrix.toLinAlgEquiv'
  let e' := C.regularAdjoint hγ e
  have he' : IsIdempotentElem e' := by
    show e' * e' = e'
    exact ((C.regularAdjoint hγ).map_mul e e).symm.trans (congrArg (C.regularAdjoint hγ) he)
  let P : AdjointProjections C.antidiagonalForm :=
    { left := t e.val
      right := t e'.val
      left_idempotent := by
        show t e.val * t e.val = t e.val
        rw [← map_mul]
        exact congrArg (fun x : C.regularAlgebra γ => t x.val) he
      right_idempotent := by
        show t e'.val * t e'.val = t e'.val
        rw [← map_mul]
        exact congrArg (fun x : C.regularAlgebra γ => t x.val) he'
      left_mul_right := by
        rw [← map_mul, ← map_zero t]
        exact congrArg (fun x : C.regularAlgebra γ => t x.val) hz
      right_mul_left := by
        rw [← map_mul, ← map_zero t]
        exact congrArg (fun x : C.regularAlgebra γ => t x.val) ((mul_comm e' e).trans hz)
      adjoint := C.antidiagonalForm_adjoint e.val }
  let k := Module.finrank C.M P.left.range
  have hk : 0 < k := by
    change 0 < Module.finrank C.M P.left.range
    rw [Nat.pos_iff_ne_zero]
    intro h
    apply hne
    have hl := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h)
    apply Subtype.ext
    apply t.injective
    exact hl.trans (map_zero t).symm
  have hkn := P.two_mul_finrank_left_le C.antidiagonalForm_nondegenerate
  rw [Module.finrank_fin_fun] at hkn
  obtain ⟨B, l, hB₂, hB₃, hl, hkl, hB⟩ := exists_oppositeBlockShape hk hkn
  have hlr : l ≠ l.rev := by
    intro heq
    have := congrArg Fin.val heq
    simp only [Fin.val_rev, hl] at this
    omega
  let Q : AdjointProjections C.antidiagonalForm :=
    { left := t (C.projectionMask B l)
      right := t (C.projectionMask B l.rev)
      left_idempotent := by
        unfold IsIdempotentElem
        rw [← map_mul, (C.projectionMask_idempotent B l).eq]
      right_idempotent := by
        unfold IsIdempotentElem
        rw [← map_mul, (C.projectionMask_idempotent B l.rev).eq]
      left_mul_right := by rw [← map_mul, C.projectionMask_mul_of_ne B hlr, map_zero]
      right_mul_left := by rw [← map_mul, C.projectionMask_mul_of_ne B hlr.symm, map_zero]
      adjoint := by
        intro x y
        rw [C.antidiagonalForm_adjoint, C.adjointMatrix_projectionMask B hB] }
  have hd : Module.finrank C.M P.left.range = Module.finrank C.M Q.left.range := by
    change k = Module.finrank C.M (t (C.projectionMask B l)).range
    rw [C.finrank_range_projectionMask, hkl]
  obtain ⟨g, hgL, hgR⟩ := P.exists_isometry_intertwine C.antidiagonalForm_nondegenerate Q hd
  let s := C.isometrySimilitude g
  have hCommute (a : C.regularAlgebra γ) (j : Fin B.length)
      (hj : ∀ x, g.val (t a.val x) = t (C.projectionMask B j) (g.val x)) :
      Commute (C.projectionMask B j) (C.linearMatrix (MulAut.conj s γ)).val := by
    apply C.commute_conj_of_intertwine ((C.mem_regularAlgebra_iff hγ a.val).mp a.property)
    apply t.injective
    rw [map_mul, map_mul]
    have hs : t (C.linearMatrix s).val = (g.val : Module.End C.M (Fin n → C.M)) :=
      C.toLin_linearMatrix_isometrySimilitude g
    rw [hs]
    exact LinearMap.ext hj
  have hmL := hCommute e l hgL
  have hmR := hCommute e' l.rev hgR
  let shape : StandardLeviShape C.unitary := ⟨fun _ => B, fun _ => hB.symm⟩
  intro hell
  apply hell shape (C.standardLevi_constShape_ne_top B hB hlr) s
  rw [C.mem_standardLevi_iff_offBlock_eq_zero]
  intro w i j hij
  change B.coordinateBlock i ≠ B.coordinateBlock j at hij
  change (C.linearMatrix (MulAut.conj s γ)).val i j w = 0
  suffices h : (C.linearMatrix (MulAut.conj s γ)).val i j = 0 from congrFun h w
  by_contra h
  have hL : B.coordinateBlock i = l ↔ B.coordinateBlock j = l := by
    by_contra hL
    exact h (C.entry_eq_zero_of_commute_mask B l hmL hL)
  have hR : B.coordinateBlock i = l.rev ↔ B.coordinateBlock j = l.rev := by
    by_contra hR
    exact h (C.entry_eq_zero_of_commute_mask B l.rev hmR hR)
  apply hij
  by_cases hiL : B.coordinateBlock i = l
  · exact hiL.trans (hL.mp hiL).symm
  by_cases hiR : B.coordinateBlock i = l.rev
  · exact hiR.trans (hR.mp hiR).symm
  apply Fin.ext
  have hiL' : (B.coordinateBlock i).val ≠ l.val := fun h => hiL (Fin.ext h)
  have hiR' : (B.coordinateBlock i).val ≠ l.rev.val := fun h => hiR (Fin.ext h)
  have hjL' : (B.coordinateBlock j).val ≠ l.val := fun h => hiL (hL.mpr (Fin.ext h))
  have hjR' : (B.coordinateBlock j).val ≠ l.rev.val := fun h => hiR (hR.mpr (Fin.ext h))
  have hi := (B.coordinateBlock i).isLt
  have hj := (B.coordinateBlock j).isLt
  simp only [Fin.val_rev, hl] at hiL' hiR' hjL' hjR'
  omega

/-- Ellipticity over a field coefficient algebra forces the adjoint to preserve every
maximal ideal of the regular algebra. -/
theorem regularAdjoint_mem_of_isElliptic {γ : C.G} (hγ : C.IsRegularSemisimple γ)
    (hell : C.IsElliptic γ) (I : Ideal (C.regularAlgebra γ)) (hI : I.IsMaximal)
    {x : C.regularAlgebra γ} (hx : x ∈ I) : C.regularAdjoint hγ x ∈ I := by
  classical
  by_contra hn
  let A := C.regularAlgebra γ
  let τ := C.regularAdjoint hγ
  let : IsReduced A := C.regularAlgebra_isReduced hγ
  let : I.IsMaximal := hI
  let i : MaximalSpectrum A := ⟨I, hI⟩
  let j : MaximalSpectrum A := ⟨I.comap τ.toRingHom,
    Ideal.comap_isMaximal_of_surjective τ.toRingHom τ.surjective⟩
  have hji : j ≠ i := by
    intro h
    have h' : I.comap τ.toRingHom = I := congrArg MaximalSpectrum.asIdeal h
    exact hn (show x ∈ I.comap τ.toRingHom by rw [h']; exact hx)
  let E := IsArtinianRing.equivPi A
  let e := E.symm (Pi.single i 1)
  have hE : E e = Pi.single i 1 := E.apply_symm_apply _
  have he : IsIdempotentElem e := by
    apply E.injective
    rw [map_mul, hE, ← Pi.single_mul, one_mul]
  have hne : e ≠ 0 := by
    intro hez
    have h := congrFun hE i
    rw [hez, map_zero, Pi.zero_apply, Pi.single_eq_same] at h
    exact zero_ne_one h
  have hEzero {k : MaximalSpectrum A} (hk : k ≠ i) : E e k = 0 := by
    rw [hE, Pi.single_eq_of_ne hk]
  have hj : e ∈ j.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp (hEzero hji)
  have hi : E (τ e) i = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hj
  have hz : e * τ e = 0 := by
    apply E.injective
    rw [map_mul, map_zero]
    funext k
    change E e k * E (τ e) k = 0
    by_cases hk : k = i
    · rw [hk, hi, mul_zero]
    · rw [hEzero hk, zero_mul]
  exact C.not_isElliptic_of_orthogonal_idempotent hγ he hne hz hell

end Langlands.BaseChange.Unitary.SimilitudeModel
