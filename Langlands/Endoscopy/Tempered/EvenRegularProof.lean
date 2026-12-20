import Langlands.Endoscopy.Tempered.EvenRegularStatement
import Langlands.Endoscopy.Classical.EvenOrthogonalSource
import Langlands.Endoscopy.Classical.EvenOrthogonalComponentProof

noncomputable section

namespace Langlands.Endoscopy.EvenOrthogonal
open scoped _root_.Matrix
universe u v

variable {m : ℕ} {F K : Type*} [Field F] [Field K]

private theorem fork_ne (i j : Simple m) : rootRow i ≠ (rootCol j).swap := by
  cases j <;> simp [rootRow, rootCol]

private theorem root_inj (i j : Simple m) :
    rootRow i = rootRow j ∧ rootCol i = rootCol j ↔ i = j := by
  cases i <;> cases j <;> simp [rootRow, rootCol, Subtype.val_inj]
  rintro rfl
  rfl

private theorem swap_inj (a b : Index m) : a.swap = b.swap ↔ a = b := by
  cases a <;> cases b <;> simp

private theorem trace_pair (i j : Simple m) :
    Matrix.trace (positiveSimple K i * negativeSimple K j) = if i = j then 2 else 0 := by
  rw [negativeSimple, positiveSimple, Matrix.sub_mul, Matrix.trace_sub,
    Matrix.trace_single_mul, Matrix.trace_single_mul]
  simp only [positiveSimple, Matrix.transpose_apply, Matrix.sub_apply, Matrix.single_apply,
    one_smul, fork_ne, Ne.symm (fork_ne _ _), false_and, ite_false, swap_inj, root_inj]
  have h : rootCol j = rootCol i ∧ rootRow j = rootRow i ↔ j = i :=
    and_comm.trans (root_inj j i)
  by_cases hij : j = i
  · subst i; norm_num
  · simp [h, hij, Ne.symm hij]

variable [CharZero F] [CharZero K]

omit [CharZero F] in
private theorem reciprocal (x : Index m) :
    regularEntry m F x.swap = (regularEntry m F x)⁻¹ := by
  rcases x with (_|i)|(_|i) <;> simp [regularEntry]

private theorem paired (x : Index m) :
    regularEntry m F x * regularEntry m F x.swap = 1 := by
  rcases x with (_|i)|(_|i) <;> simp [regularEntry]

private theorem diag_det (m : ℕ) (F : Type*) [Field F] [CharZero F] :
    (Matrix.diagonal (regularEntry m F)).det = 1 := by
  rw [Matrix.det_diagonal, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun i _ => paired (.inl i))

private def scaleEquiv (m : ℕ) (F : Type*) [Field F] [CharZero F] : Space m F ≃ₗ[F] Space m F where
  toFun x i := regularEntry m F i * x i
  invFun x i := regularEntry m F i.swap * x i
  left_inv x := by funext i; exact (mul_left_comm _ _ _).trans (by rw [← mul_assoc, paired, one_mul])
  right_inv x := by funext i; dsimp; rw [← mul_assoc, paired, one_mul]
  map_add' x y := by funext i; exact mul_add _ _ _
  map_smul' a x := by funext i; exact mul_left_comm _ _ _

private def scaleIsometry (m : ℕ) (d : Fˣ) : full m d := ⟨scaleEquiv m F, by
  intro v w
  change pairing m d (scaleEquiv m F v) (scaleEquiv m F w) = pairing m d v w
  simp only [pairing, scaleEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [mul_mul_mul_comm, mul_mul_mul_comm (regularEntry m F (.inr (some i)))]
    simp [regularEntry]
  · simp [regularEntry]⟩

private theorem scale_matrix (m : ℕ) (d : Fˣ) :
    matrix (scaleIsometry m d) = Matrix.diagonal (regularEntry m F) := by
  ext i j
  rw [matrix, LinearMap.toMatrix'_apply, Matrix.diagonal_apply]
  change regularEntry m F i * (Pi.single j 1 : Space m F) i = _
  by_cases hij : i = j <;> simp [hij]

omit [CharZero K] in
private theorem adj_entry (i : Simple m) :
    regularEntry m K (rootRow i) = 2 * regularEntry m K (rootCol i) := by
  rcases i with i|⟨i,hi⟩
  · by_cases h : i.val + 1 < m
    · simp only [rootRow, rootCol, Sum.elim_inl, id_eq, dite_eq_left h, regularEntry]
      rw [show m - i.val = (m - (i.val + 1)) + 1 by omega, pow_succ']
    · simp [rootRow, rootCol, h, regularEntry, show m - i.val = 1 by omega]
  · simp [rootRow, rootCol, regularEntry, show m - i.val = 1 by omega]

private theorem single_scale (a b : Index m)
    (h : regularEntry m K b = 2 * regularEntry m K a) :
    Matrix.diagonal (regularEntry m K) * Matrix.single a b 1 =
      ((2 : K)⁻¹ • Matrix.single a b 1) * Matrix.diagonal (regularEntry m K) := by
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  split
  · next h' => obtain ⟨rfl,rfl⟩ := h'; rw [h, mul_one, mul_one, inv_mul_cancel_left₀ two_ne_zero]
  · simp

private theorem adj_simple (i : Simple m) :
    Matrix.diagonal (regularEntry m K) * negativeSimple K i =
      ((2 : K)⁻¹ • negativeSimple K i) * Matrix.diagonal (regularEntry m K) := by
  have h : regularEntry m K (rootCol i).swap = 2 * regularEntry m K (rootRow i).swap := by
    rw [reciprocal, reciprocal, adj_entry, mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
  rw [negativeSimple, positiveSimple, Matrix.transpose_sub, Matrix.transpose_single,
    Matrix.transpose_single, Matrix.mul_sub, smul_sub, Matrix.sub_mul,
    single_scale _ _ (adj_entry i), single_scale _ _ h]

omit [CharZero K] in
private theorem change_diag (m : ℕ) (r : K) :
    changeBasis m r * Matrix.diagonal (regularEntry m K) =
      Matrix.diagonal (regularEntry m K) * changeBasis m r := by
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : i = j
  · subst j; exact mul_comm _ _
  · rcases i with (_|i)|(_|i) <;> rcases j with (_|j)|(_|j) <;>
      simp only [changeBasis, Matrix.of_apply, ite_eq_right h, zero_mul, mul_zero] <;>
      simp [regularEntry]

omit [CharZero K] [CharZero F] in
private theorem mapped_diag (m : ℕ) [Algebra F K] :
    (Matrix.diagonal (regularEntry m F)).map (algebraMap F K) =
      Matrix.diagonal (regularEntry m K) := by
  ext i j
  by_cases h : i = j
  · subst j; rcases i with (_|i)|(_|i) <;> simp [regularEntry, map_ofNat]
  · simp [h]

theorem evenRegular : EvenRegularStatement.{u,v} := by
  intro F _ _ m d
  have hg := scale_matrix m d
  have hdet : scaleIsometry m d ∈ special m d := by
    rw [mem_special_iff, hg, diag_det]
  refine ⟨⟨scaleIsometry m d, hdet⟩, hg, ?_⟩
  intro K _ _ _ r hr
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hc := (sourceStatement F m d K r hr).1
  dsimp only
  have hs : sourceMatrix r (scaleIsometry m d) = Matrix.diagonal (regularEntry m K) := by
    rw [sourceMatrix, hg, mapped_diag, change_diag,
      Matrix.mul_nonsing_inv_cancel_right _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hc)]
  rw [hs]
  refine ⟨rfl, trace_pair, ?_⟩
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [adj_simple, Matrix.mul_nonsing_inv_cancel_right _ _ (by rw [diag_det]; exact isUnit_one)]

end Langlands.Endoscopy.EvenOrthogonal
