import Langlands.Shimura.Unitary.HarrisDistinguishedCompactFactor
import Langlands.Shimura.Unitary.HarrisWittLevi

/-! # The positive compact block of the Harris pair -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Shimura

open Langlands.Algebra.RankOneMatrix
open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [DecidableEq I] (d : I) (r : ℕ)
local notation "J" => Fin (r + 1)
local notation "D" => Fin (r + 2)
local notation "Mat" => Matrix D D ℂ
local notation "𝔤" => HarrisLieAlgebra (r + 2) I
local notation "𝔨" => harrisKAlgebra (r + 2) I d
local notation "𝔩" => harrisWittLevi d r
local notation "N" => harrisWittPositive d r
local notation "b" => Fin.last (r + 1)

/-- Number the negative coordinate by `none` and the positive coordinates by `some`. -/
def harrisProjectiveIndex : D ≃ Option J := finSuccEquiv' b

@[simp] theorem harrisProjectiveIndex_last : harrisProjectiveIndex r b = none :=
  finSuccEquiv'_at b

@[simp] theorem harrisProjectiveIndex_castSucc (i : J) :
    harrisProjectiveIndex r i.castSucc = some i :=
  finSuccEquiv'_below (Fin.castSucc_lt_last i)

private def optionBlock (A : Matrix J J ℂ) (z : ℂ) : Matrix (Option J) (Option J) ℂ
  | none, none => z
  | some i, some j => A i j
  | _, _ => 0

/-- The diagonal block matrix with an arbitrary scalar on the negative coordinate. -/
def harrisPositiveBlock (A : Matrix J J ℂ) (z : ℂ) : Mat :=
  Matrix.reindex (harrisProjectiveIndex r).symm (harrisProjectiveIndex r).symm (optionBlock r A z)

@[simp] theorem harrisPositiveBlock_castSucc (A : Matrix J J ℂ) (z : ℂ) (i j : J) :
    harrisPositiveBlock r A z i.castSucc j.castSucc = A i j := by
  simp [harrisPositiveBlock, Matrix.reindex_apply, optionBlock]

@[simp] theorem harrisPositiveBlock_last (A : Matrix J J ℂ) (z : ℂ) :
    harrisPositiveBlock r A z b b = z := by
  simp [harrisPositiveBlock, Matrix.reindex_apply, optionBlock]

@[simp] theorem harrisPositiveBlock_castSucc_last (A : Matrix J J ℂ) (z : ℂ) (i : J) :
    harrisPositiveBlock r A z i.castSucc b = 0 := by
  simp [harrisPositiveBlock, Matrix.reindex_apply, optionBlock]

@[simp] theorem harrisPositiveBlock_last_castSucc (A : Matrix J J ℂ) (z : ℂ) (i : J) :
    harrisPositiveBlock r A z b i.castSucc = 0 := by
  simp [harrisPositiveBlock, Matrix.reindex_apply, optionBlock]

private theorem last_ne_castSucc (i : J) : b ≠ i.castSucc := (Fin.castSucc_ne_last i).symm

theorem harrisPositiveBlock_mul (A B : Matrix J J ℂ) (z w : ℂ) :
    harrisPositiveBlock r A z * harrisPositiveBlock r B w =
      harrisPositiveBlock r (A * B) (z * w) := by
  classical
  let e := Matrix.reindexAlgEquiv ℂ ℂ (harrisProjectiveIndex r).symm
  change e (optionBlock r A z) * e (optionBlock r B w) = e (optionBlock r (A * B) (z * w))
  rw [← map_mul]
  apply congrArg e
  apply Matrix.ext
  intro i j
  cases i <;> cases j <;> simp [Matrix.mul_apply, Fintype.sum_option, optionBlock]

@[simp] theorem harrisPositiveBlock_one : harrisPositiveBlock r 1 1 = 1 := by
  apply Matrix.ext
  intro i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [Matrix.one_apply, Fin.castSucc_ne_last, last_ne_castSucc]

theorem harrisPositiveBlock_star (A : Matrix J J ℂ) (z : ℂ) :
    star (harrisPositiveBlock r A z) = harrisPositiveBlock r (star A) (star z) := by
  apply Matrix.ext
  intro i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [Matrix.star_apply]

private theorem harrisPositiveBlock_signature :
    signatureMatrix (r + 2) ((r + 2) - 1) = harrisPositiveBlock r 1 (-1) := by
  apply Matrix.ext
  intro i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [signatureMatrix, Matrix.diagonal_apply, Matrix.one_apply, Fin.castSucc_ne_last,
      last_ne_castSucc, Nat.le_of_lt_succ (Fin.isLt _ : _ < r + 1)]

theorem harrisPositiveBlock_commute (A : Matrix J J ℂ) (z : ℂ) :
    Commute (harrisPositiveBlock r A z) (signatureMatrix (r + 2) ((r + 2) - 1)) := by
  rw [commute_iff_eq, harrisPositiveBlock_signature, harrisPositiveBlock_mul, harrisPositiveBlock_mul,
    mul_one, one_mul, mul_comm z (-1)]

private def positiveUnitaryMatrix : Matrix.unitaryGroup J ℂ →* Matrix.unitaryGroup D ℂ where
  toFun k := ⟨harrisPositiveBlock r k 1, by
    rw [Matrix.mem_unitaryGroup_iff, harrisPositiveBlock_star, star_one, harrisPositiveBlock_mul,
      one_mul, Matrix.mem_unitaryGroup_iff.mp k.2, harrisPositiveBlock_one]⟩
  map_one' := Subtype.ext (harrisPositiveBlock_one r)
  map_mul' k k' := Subtype.ext (by
    change harrisPositiveBlock r ((k : Matrix J J ℂ) * k') 1 =
      harrisPositiveBlock r k 1 * harrisPositiveBlock r k' 1
    rw [harrisPositiveBlock_mul, one_mul])

private def positiveMatrixUnits : Matrix.unitaryGroup J ℂ →* (I → Mat)ˣ :=
  MulEquiv.piUnits.symm.toMonoidHom.comp
    ((MonoidHom.mulSingle (fun _ : I => Matˣ) d).comp
      (Unitary.toUnits.comp (positiveUnitaryMatrix r)))

private theorem positiveMatrixUnits_apply (k : Matrix.unitaryGroup J ℂ) (i : I) :
    (positiveMatrixUnits d r k : I → Mat) i =
      Pi.mulSingle (M := fun _ : I => Mat) d (harrisPositiveBlock r k 1) i := by
  by_cases hi : i = d
  · subst i
    change ((Pi.mulSingle (M := fun _ : I => Matˣ) d
      (Unitary.toUnits (positiveUnitaryMatrix r k)) d : Matˣ) : Mat) = _
    simp [positiveUnitaryMatrix]
  · change ((Pi.mulSingle (M := fun _ : I => Matˣ) d
      (Unitary.toUnits (positiveUnitaryMatrix r k)) i : Matˣ) : Mat) = _
    simp [Pi.mulSingle_eq_of_ne hi]

/-- The compact unitary group on the positive block, with multiplier one. -/
def harrisPositiveCompact : Matrix.unitaryGroup J ℂ →* harrisKInfinity (r + 2) I d := by
  let f : Matrix.unitaryGroup J ℂ →* (I → Mat)ˣ × ℝˣ :=
    (positiveMatrixUnits d r).prod (1 : Matrix.unitaryGroup J ℂ →* ℝˣ)
  let g : Matrix.unitaryGroup J ℂ →* HarrisRealGroup (r + 2) I d :=
    f.codRestrict _ (fun k => by
      rw [(harrisArchimedeanInvolution (r + 2) I d).mem_similitudes_iff]
      funext i
      change (positiveMatrixUnits d r k : I → Mat) i *
        signatureAdjoint (r + 2) (if i = d then (r + 2) - 1 else r + 2)
          ((positiveMatrixUnits d r k : I → Mat) i) = 1
      rw [positiveMatrixUnits_apply]
      by_cases hi : i = d
      · subst i
        simp only [Pi.mulSingle_eq_same]
        let u := harrisPositiveBlock r k 1
        let Q := signatureMatrix (r + 2) ((r + 2) - 1)
        change u * (Q * star u * Q) = 1
        have hu : u * star u = 1 :=
          (positiveUnitaryMatrix r k).2.2
        rw [← mul_assoc, ← mul_assoc, (harrisPositiveBlock_commute r k 1).eq,
          mul_assoc Q u (star u), hu, mul_one, signatureMatrix_sq]
      · rw [Pi.mulSingle_eq_of_ne hi, (signatureAdjoint _ _).apply_one, mul_one])
  exact g.codRestrict _ (fun k => mem_harrisKInfinity_of_commute d (by
    change (positiveMatrixUnits d r k : I → Mat) d * _ =
      _ * (positiveMatrixUnits d r k : I → Mat) d
    rw [positiveMatrixUnits_apply, Pi.mulSingle_eq_same]
    exact (harrisPositiveBlock_commute r k 1).eq))

@[simp] theorem harrisPositiveCompact_multiplier (k : Matrix.unitaryGroup J ℂ) :
    (harrisArchimedeanInvolution (r + 2) I d).multiplier (harrisPositiveCompact d r k) = 1 :=
  rfl

theorem harrisPositiveCompact_matrices (k : Matrix.unitaryGroup J ℂ) (i : I) :
    (((harrisPositiveCompact d r k).val.val.1 : (I → Mat)ˣ) : I → Mat) i =
      Pi.mulSingle (M := fun _ : I => Mat) d (harrisPositiveBlock r k 1) i :=
  positiveMatrixUnits_apply d r k i

theorem continuous_harrisPositiveCompact : Continuous (harrisPositiveCompact d r) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  change Continuous (fun k => (positiveMatrixUnits d r k, (1 : ℝˣ)))
  apply Continuous.prodMk _ continuous_const
  have hv : Continuous (fun k : Matrix.unitaryGroup J ℂ => harrisPositiveBlock r k 1) := by
    apply continuous_matrix
    intro i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · simpa only [harrisPositiveBlock_last] using
        (continuous_const : Continuous fun _ : Matrix.unitaryGroup J ℂ => (1 : ℂ))
    · simpa only [harrisPositiveBlock_last_castSucc] using
        (continuous_const : Continuous fun _ : Matrix.unitaryGroup J ℂ => (0 : ℂ))
    · simpa only [harrisPositiveBlock_castSucc_last] using
        (continuous_const : Continuous fun _ : Matrix.unitaryGroup J ℂ => (0 : ℂ))
    · rename_i i j
      have hc : Continuous (fun k : Matrix.unitaryGroup J ℂ => (k : Matrix J J ℂ)) :=
        continuous_subtype_val
      simpa only [harrisPositiveBlock_castSucc] using
        hc.matrix_elem i j
  have hu : Continuous (Unitary.toUnits.comp (positiveUnitaryMatrix r)) :=
    Units.continuous_iff.mpr ⟨hv, continuous_star.comp hv⟩
  exact ContinuousMulEquiv.piUnits.symm.continuous.comp ((continuous_mulSingle d).comp hu)

private theorem harrisPositiveBlock_add (A B : Matrix J J ℂ) (z w : ℂ) :
    harrisPositiveBlock r (A + B) (z + w) = harrisPositiveBlock r A z + harrisPositiveBlock r B w := by
  apply Matrix.ext
  intro i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp

private theorem harrisPositiveBlock_sub (A B : Matrix J J ℂ) (z w : ℂ) :
    harrisPositiveBlock r (A - B) (z - w) = harrisPositiveBlock r A z - harrisPositiveBlock r B w := by
  apply Matrix.ext
  intro i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp

private theorem harrisPositiveBlock_smul (c : ℂ) (A : Matrix J J ℂ) (z : ℂ) :
    harrisPositiveBlock r (c • A) (c * z) = c • harrisPositiveBlock r A z := by
  apply Matrix.ext
  intro i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp

/-- The Lie inclusion supported on the positive block at the distinguished place. -/
def harrisPositiveCompactLie : Matrix J J ℂ →ₗ⁅ℂ⁆ 𝔤 where
  toFun X := HarrisLieAlgebra.mk 0 (Pi.single d (harrisPositiveBlock r X 0))
  map_add' X Y := by
    apply HarrisLieAlgebra.ext
    · change (0 : ℂ) = 0 + 0
      simp
    · change Pi.single (M := fun _ : I => Mat) d (harrisPositiveBlock r (X + Y) 0) =
        Pi.single d (harrisPositiveBlock r X 0) + Pi.single d (harrisPositiveBlock r Y 0)
      rw [← Pi.single_add, ← harrisPositiveBlock_add, add_zero]
  map_smul' c X := by
    apply HarrisLieAlgebra.ext
    · change (0 : ℂ) = c * 0
      rw [mul_zero]
    · change Pi.single (M := fun _ : I => Mat) d (harrisPositiveBlock r (c • X) 0) =
        c • Pi.single d (harrisPositiveBlock r X 0)
      rw [← Pi.single_smul', ← harrisPositiveBlock_smul, mul_zero]
  map_lie' {X Y} := by
    apply HarrisLieAlgebra.ext
    · change (0 : ℂ) = 0 * 0 - 0 * 0
      simp
    · simp only [HarrisLieAlgebra.matrices_mk, HarrisLieAlgebra.matrices_lie]
      rw [Ring.lie_def, ← Pi.single_mul, ← Pi.single_mul, ← Pi.single_sub,
        harrisPositiveBlock_mul, harrisPositiveBlock_mul, ← harrisPositiveBlock_sub]
      simp

@[simp] theorem harrisPositiveCompactLie_factor (X : Matrix J J ℂ) :
    (harrisPositiveCompactLie d r X).factor = 0 := rfl

theorem harrisPositiveCompactLie_matrices (X : Matrix J J ℂ) :
    (harrisPositiveCompactLie d r X).matrices =
      Pi.single (M := fun _ : I => Mat) d (harrisPositiveBlock r X 0) := rfl

/-- Tangent curves of the compact positive block give the declared Lie inclusion. -/
theorem isHarrisTangent_harrisPositiveCompact (γ : ℝ → Matrix.unitaryGroup J ℂ)
    (X : Matrix J J ℂ) (hγ : γ 0 = 1)
    (hX : ∀ i j, HasDerivAt (fun t => (γ t : Matrix J J ℂ) i j) (X i j) 0) :
    IsHarrisTangent (r + 2) I d (fun t => (harrisPositiveCompact d r (γ t) :
      HarrisRealGroup (r + 2) I d)) (harrisPositiveCompactLie d r X) := by
  refine ⟨?_, ?_, ?_⟩
  · change (harrisPositiveCompact d r (γ 0) : HarrisRealGroup (r + 2) I d) = 1
    rw [hγ, map_one]
    rfl
  · simpa only [harrisPositiveCompact_multiplier, harrisPositiveCompactLie_factor,
      Units.val_one, Complex.ofReal_one] using (hasDerivAt_const (0 : ℝ) (1 : ℂ))
  · intro j a l
    simp only [harrisPositiveCompact_matrices, harrisPositiveCompactLie_matrices]
    by_cases hj : j = d
    · subst j
      simp only [Pi.mulSingle_eq_same, Pi.single_eq_same]
      induction a using Fin.lastCases <;> induction l using Fin.lastCases
      · simpa only [harrisPositiveBlock_last] using (hasDerivAt_const (0 : ℝ) (1 : ℂ))
      · simpa only [harrisPositiveBlock_last_castSucc] using (hasDerivAt_const (0 : ℝ) (0 : ℂ))
      · simpa only [harrisPositiveBlock_castSucc_last] using (hasDerivAt_const (0 : ℝ) (0 : ℂ))
      · simpa only [harrisPositiveBlock_castSucc] using hX _ _
    · simpa only [Pi.mulSingle_eq_of_ne hj, Pi.single_eq_of_ne hj, Matrix.zero_apply] using
        (hasDerivAt_const (0 : ℝ) ((1 : Mat) a l))

omit [DecidableEq I] in
private theorem matrices_eq_block_of_mem_k (X : 𝔤) (hX : X ∈ 𝔨) :
    X.matrices d = harrisPositiveBlock r
      (fun i j => X.matrices d i.castSucc j.castSucc) (X.matrices d b b) := by
  let M : Mat := X.matrices d
  change M = harrisPositiveBlock r (fun i j => M i.castSucc j.castSucc) (M b b)
  have h : M * signatureMatrix (r + 2) ((r + 2) - 1) =
      signatureMatrix (r + 2) ((r + 2) - 1) * M := hX
  have hl : ¬ r + 1 < r + 2 - 1 := by omega
  have hp (i : J) : i.val < r + 2 - 1 := by have hi := i.isLt; omega
  apply Matrix.ext
  intro i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · exact (harrisPositiveBlock_last r _ _).symm
  · rename_i j
    have he := congrArg (fun M : Mat => M b j.castSucc) h
    simp only [signatureMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul] at he
    simp only [Fin.val_last, Fin.val_castSucc, hl, hp j, ite_false, ite_true] at he
    have hz : (2 : ℂ) * M b j.castSucc = 0 := by linear_combination he
    exact ((mul_eq_zero.mp hz).resolve_left (by norm_num)).trans
      (harrisPositiveBlock_last_castSucc r _ _ j).symm
  · rename_i i
    have he := congrArg (fun M : Mat => M i.castSucc b) h
    simp only [signatureMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul] at he
    simp only [Fin.val_last, Fin.val_castSucc, hl, hp i, ite_false, ite_true] at he
    have hz : (2 : ℂ) * M i.castSucc b = 0 := by linear_combination -he
    exact ((mul_eq_zero.mp hz).resolve_left (by norm_num)).trans
      (harrisPositiveBlock_castSucc_last r _ _ i).symm
  · rename_i i j
    exact (harrisPositiveBlock_castSucc r (fun a l => M a.castSucc l.castSucc) (M b b) i j).symm

private theorem exists_levi_add_positiveBlock_of_mem_k (X : 𝔨) :
    ∃ (Y : 𝔩) (A : Matrix J J ℂ), (X : 𝔤) = (Y : 𝔤) + harrisPositiveCompactLie d r A := by
  let c := X.1.matrices d b b
  let B : Matrix J J ℂ := fun i j => X.1.matrices d i.castSucc j.castSucc
  let A := B - c • 1
  let Y := (X : 𝔤) - harrisPositiveCompactLie d r A
  have hmat : Y.matrices d = c • (1 : Mat) := by
    change (X.1.matrices - (harrisPositiveCompactLie d r A).matrices) d = c • (1 : Mat)
    rw [Pi.sub_apply, harrisPositiveCompactLie_matrices, Pi.single_eq_same,
      matrices_eq_block_of_mem_k d r X X.2]
    change harrisPositiveBlock r B c - harrisPositiveBlock r A 0 = c • (1 : Mat)
    rw [← harrisPositiveBlock_sub, show B - A = c • (1 : Matrix J J ℂ) by
      simp [A], sub_zero]
    simpa only [mul_one, harrisPositiveBlock_one] using harrisPositiveBlock_smul r c 1 1
  have hymem : Y ∈ 𝔩 := by
    rw [mem_harrisWittLevi]
    intro i j hij
    change (wittConjugation (harrisWitt_indices_ne r)).symm (Y.matrices d) i j = 0
    rw [hmat, map_smul, map_one, Matrix.smul_apply, Matrix.one_apply_ne (ne_of_apply_ne _ hij),
      smul_zero]
  exact ⟨⟨Y, hymem⟩, A, (sub_add_cancel _ _).symm⟩

/-- The positive block, split centralizer, and positive split Lie algebra
span the complex Harris matrix Lie algebra. -/
theorem exists_harrisWitt_levi_add_positive_add_compactBlock (X : 𝔤) :
    ∃ (Y : 𝔩) (Z : N) (A : Matrix J J ℂ),
      X = (Y : 𝔤) + (Z : 𝔤) + harrisPositiveCompactLie d r A := by
  let W := harrisWittProjection d r X
  let f := harrisWittLie d r
  obtain ⟨P, c, Q, hW⟩ :=
    exists_positive_smul_splitElement_add_compact (harrisWitt_indices_ne r) W
  have hP : f P ∈ N := ⟨P, P.2, rfl⟩
  have hQ : f Q ∈ 𝔨 := (harrisWittLie_mem_kAlgebra d r Q).mpr Q.2
  have hK : X - f W ∈ 𝔨 := by
    change Commute ((X - f W).matrices d) (signatureMatrix (r + 2) ((r + 2) - 1))
    have he : (X - f W).matrices d = 0 := by simp [f, W, harrisWittProjection]
    rw [he]
    exact Commute.zero_left _
  let T : 𝔨 := ⟨f Q + (X - f W), (𝔨).add_mem hQ hK⟩
  obtain ⟨Y, A, hT⟩ := exists_levi_add_positiveBlock_of_mem_k d r T
  have hH : harrisWittSplitElement d r ∈ 𝔩 := lie_self _
  refine ⟨Y + c • ⟨_, hH⟩, ⟨f P, hP⟩, A, ?_⟩
  change X = (Y : 𝔤) + c • f (splitElement (0 : D) b) + f P + harrisPositiveCompactLie d r A
  have h : X = f P + c • f (splitElement (0 : D) b) + (T : 𝔤) := by
    change X = f P + c • f (splitElement (0 : D) b) + (f Q + (X - f W))
    conv_rhs => rw [hW, map_add, map_add, map_smul]
    abel
  rw [hT] at h
  rw [h]
  abel

end Langlands.Shimura
