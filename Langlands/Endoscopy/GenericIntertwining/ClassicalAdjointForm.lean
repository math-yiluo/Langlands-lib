import Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointModel

/-! # Antidiagonal forms: isometries, class subspaces and inner coordinates -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ClassicalPinned MatrixWeight PinnedRoot OppositeRoot
open scoped Matrix

namespace ClassicalAdjoint

namespace AntiForm

/-- Signs of an antidiagonal `ε`-symmetric form on `Fin d`: the form pairs the
coordinate `a` with `a.rev` with coefficient `s a`. -/
structure Signs (d : ℕ) where
  s : Fin d → ℂ
  ε : ℂ
  ne : ∀ a, s a ≠ 0
  rev : ∀ a, s a.rev = ε * s a
  sq : ε * ε = 1

section Basic

variable {d : ℕ}

/-- The Gram matrix of the form. -/
def gramOf (S : Signs d) : Mat d := Matrix.of fun a b => if b = a.rev then S.s a else 0

theorem gramOf_apply (S : Signs d) (a b : Fin d) :
    gramOf S a b = if b = a.rev then S.s a else 0 := rfl

theorem gramOf_mulVec (S : Signs d) (v : Fin d → ℂ) (i : Fin d) :
    (gramOf S *ᵥ v) i = S.s i * v i.rev := by
  simp only [Matrix.mulVec, dotProduct, gramOf_apply]
  rw [Finset.sum_eq_single i.rev]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- The bilinear form. -/
def bil (S : Signs d) (u v : Fin d → ℂ) : ℂ := u ⬝ᵥ (gramOf S *ᵥ v)

theorem bil_apply (S : Signs d) (u v : Fin d → ℂ) : bil S u v = ∑ i, u i * S.s i * v i.rev := by
  simp only [bil, dotProduct, gramOf_mulVec, mul_assoc]

theorem bil_add_left (S : Signs d) (u u' v : Fin d → ℂ) :
    bil S (u + u') v = bil S u v + bil S u' v := add_dotProduct _ _ _

theorem bil_add_right (S : Signs d) (u v v' : Fin d → ℂ) :
    bil S u (v + v') = bil S u v + bil S u v' := by
  simp only [bil, Matrix.mulVec_add, dotProduct_add]

theorem bil_sub_left (S : Signs d) (u u' v : Fin d → ℂ) :
    bil S (u - u') v = bil S u v - bil S u' v := sub_dotProduct _ _ _

theorem bil_sub_right (S : Signs d) (u v v' : Fin d → ℂ) :
    bil S u (v - v') = bil S u v - bil S u v' := by
  simp only [bil, Matrix.mulVec_sub, dotProduct_sub]

theorem bil_smul_left (S : Signs d) (t : ℂ) (u v : Fin d → ℂ) :
    bil S (t • u) v = t * bil S u v := by
  simp only [bil, smul_dotProduct, smul_eq_mul]

theorem bil_smul_right (S : Signs d) (t : ℂ) (u v : Fin d → ℂ) :
    bil S u (t • v) = t * bil S u v := by
  simp only [bil, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

theorem bil_zero_left (S : Signs d) (v : Fin d → ℂ) : bil S 0 v = 0 := zero_dotProduct _

theorem bil_zero_right (S : Signs d) (u : Fin d → ℂ) : bil S u 0 = 0 := by
  simp [bil]

theorem bil_single_left (S : Signs d) (a : Fin d) (v : Fin d → ℂ) :
    bil S (Pi.single a 1) v = S.s a * v a.rev := by
  rw [bil, single_dotProduct, one_mul, gramOf_mulVec]

theorem bil_single_right (S : Signs d) (u : Fin d → ℂ) (b : Fin d) :
    bil S u (Pi.single b 1) = u b.rev * S.s b.rev := by
  rw [bil_apply, Finset.sum_eq_single b.rev]
  · simp
  · intro i _ hi
    have : i.rev ≠ b := fun e => hi (by rw [← e, Fin.rev_rev])
    simp [this]
  · simp

theorem bil_single_single (S : Signs d) (a b : Fin d) :
    bil S (Pi.single a 1) (Pi.single b 1) = gramOf S a b := by
  rw [bil_single_left, gramOf_apply]
  by_cases h : b = a.rev
  · simp [h]
  · have : a.rev ≠ b := fun e => h e.symm
    simp [this, h]

theorem bil_comm (S : Signs d) (u v : Fin d → ℂ) : bil S v u = S.ε * bil S u v := by
  rw [bil_apply, bil_apply, Finset.mul_sum]
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fin.revPerm_apply, Fin.rev_rev, S.rev]
  ring

/-- Isometries of the form. -/
def Iso (S : Signs d) (M : Mat d) : Prop := Mᵀ * gramOf S * M = gramOf S

theorem transpose_mul_gramOf_mul_apply (S : Signs d) (M N : Mat d) (a b : Fin d) :
    (Mᵀ * gramOf S * N) a b = bil S (fun i => M i a) (fun i => N i b) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, bil]
  simp only [dotProduct, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply]
  rfl

theorem iso_iff (S : Signs d) (M : Mat d) :
    Iso S M ↔ ∀ a b, bil S (fun i => M i a) (fun i => M i b) = gramOf S a b := by
  constructor
  · intro h a b
    rw [← transpose_mul_gramOf_mul_apply, h]
  · intro h
    ext a b
    rw [transpose_mul_gramOf_mul_apply, h]

theorem bil_mulVec {S : Signs d} {M : Mat d} (hM : Iso S M) (u v : Fin d → ℂ) :
    bil S (M *ᵥ u) (M *ᵥ v) = bil S u v := by
  simp only [bil]
  rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
    Matrix.vecMul_vecMul, ← Matrix.mul_assoc, hM, Matrix.dotProduct_mulVec]

theorem iso_one (S : Signs d) : Iso S 1 := by
  simp [Iso]

theorem iso_mul {S : Signs d} {M N : Mat d} (hM : Iso S M) (hN : Iso S N) : Iso S (M * N) := by
  unfold Iso at *
  rw [Matrix.transpose_mul]
  calc Nᵀ * Mᵀ * gramOf S * (M * N) = Nᵀ * (Mᵀ * gramOf S * M) * N := by
        simp only [Matrix.mul_assoc]
    _ = gramOf S := by rw [hM, hN]

theorem iso_inv {S : Signs d} {g : GL (Fin d) ℂ} (hg : Iso S g.val) : Iso S (g⁻¹).val := by
  unfold Iso at *
  calc (g⁻¹).valᵀ * gramOf S * (g⁻¹).val
      = (g⁻¹).valᵀ * (g.valᵀ * gramOf S * g.val) * (g⁻¹).val := by rw [hg]
    _ = (g.val * (g⁻¹).val)ᵀ * gramOf S * (g.val * (g⁻¹).val) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = gramOf S := by
        rw [Units.mul_inv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

theorem iso_conj {S : Signs d} {g x : GL (Fin d) ℂ} (hg : Iso S g.val) (hx : Iso S x.val) :
    Iso S (g⁻¹ * x * g).val := by
  rw [Units.val_mul, Units.val_mul]
  exact iso_mul (iso_mul (iso_inv hg) hx) hg

end Basic

section Classes

variable {d : ℕ} {T : Type} [AddCommGroup T] [DecidableEq T]

/-- Vectors supported on the coordinates of class `γ`. -/
def classSpace (c : Fin d → T) (γ : T) : Submodule ℂ (Fin d → ℂ) where
  carrier := {v | ∀ i, v i ≠ 0 → c i = γ}
  zero_mem' := fun _ h => absurd rfl h
  add_mem' := by
    intro u v hu hv i h
    by_cases hu' : u i = 0
    · exact hv i (by simpa [hu'] using h)
    · exact hu i hu'
  smul_mem' := by
    intro r v hv i h
    exact hv i (fun h' => h (by simp [h']))

omit [AddCommGroup T] [DecidableEq T] in
theorem mem_classSpace {c : Fin d → T} {γ : T} {v : Fin d → ℂ} :
    v ∈ classSpace c γ ↔ ∀ i, v i ≠ 0 → c i = γ := Iff.rfl

omit [DecidableEq T] in
theorem mulVec_mem_classSpace {c : Fin d → T} {M : Mat d} (hM : Blocks c false M) {γ : T}
    {v : Fin d → ℂ} (hv : v ∈ classSpace c γ) : M *ᵥ v ∈ classSpace c γ := by
  intro i hi
  simp only [Matrix.mulVec, dotProduct] at hi
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  have e := hM i j (left_ne_zero_of_mul hj)
  simp only [Bool.false_eq_true, ↓reduceIte] at e
  rw [e]
  exact hv j (right_ne_zero_of_mul hj)

omit [AddCommGroup T] [DecidableEq T] in
theorem single_mem_classSpace (c : Fin d → T) (a : Fin d) :
    (Pi.single a 1 : Fin d → ℂ) ∈ classSpace c (c a) := by
  intro i hi
  by_cases h : i = a
  · rw [h]
  · simp [h] at hi

omit [DecidableEq T] in
theorem bil_eq_zero_of_classSpace {c : Fin d → T} (hc : ∀ a, c a.rev = -c a) (S : Signs d)
    {γ δ : T} (hγδ : δ ≠ -γ) {u v : Fin d → ℂ} (hu : u ∈ classSpace c γ)
    (hv : v ∈ classSpace c δ) : bil S u v = 0 := by
  rw [bil_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases h1 : u i = 0
  · simp [h1]
  by_cases h2 : v i.rev = 0
  · simp [h2]
  exfalso
  apply hγδ
  rw [← hv _ h2, hc, hu _ h1]

/-- The determinants of the blocks of an isometry on opposite classes are inverse. -/
theorem det_classSub_mul_neg {c : Fin d → T} (hc : ∀ a, c a.rev = -c a) (S : Signs d)
    {M : Mat d} (hM : Iso S M) (hb : Blocks c false M) (γ : T) :
    (classSub c γ M).det * (classSub c (-γ) M).det = 1 := by
  let e : {a // c a = γ} ≃ {a // c a = -γ} :=
    { toFun := fun a => ⟨a.1.rev, by rw [hc, a.2]⟩
      invFun := fun b => ⟨b.1.rev, by rw [hc, b.2, neg_neg]⟩
      left_inv := fun a => Subtype.ext (Fin.rev_rev _)
      right_inv := fun b => Subtype.ext (Fin.rev_rev _) }
  let D : Matrix {a // c a = γ} {a // c a = γ} ℂ := Matrix.diagonal fun a => S.s a.1
  have key : (classSub c γ M)ᵀ * D * (classSub c (-γ) M).submatrix e e = D := by
    ext a b
    have h1 := congrFun (congrFun hM a.1) b.1.rev
    rw [transpose_mul_gramOf_mul_apply, bil_apply, gramOf_apply] at h1
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.submatrix_apply, D,
      Matrix.diagonal_apply]
    have hsum : ∑ i : Fin d, M i a.1 * S.s i * M i.rev b.1.rev =
        ∑ i : {i // c i = γ}, M i.1 a.1 * S.s i.1 * M i.1.rev b.1.rev := by
      refine Eq.trans ?_ (Finset.sum_subtype (p := fun i => c i = γ)
        (Finset.univ.filter fun i => c i = γ) (by simp)
        (fun i => M i a.1 * S.s i * M i.rev b.1.rev))
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hi
      · rfl
      · have : M i a.1 = 0 := by
          by_contra h0
          have e1 := hb i a.1 h0
          simp only [Bool.false_eq_true, ↓reduceIte] at e1
          exact hi (e1.trans a.2)
        rw [this, zero_mul, zero_mul]
    rw [hsum] at h1
    rw [show (∑ j : {a // c a = γ}, M j.1 a.1 * S.s j.1 * M (e j).1 (e b).1) = _ from h1]
    by_cases hab : a = b
    · subst hab; simp
    · have : ¬ b.1.rev = a.1.rev := fun h => hab (Subtype.ext (Fin.rev_injective h).symm)
      simp [this, hab]
  have hD : D.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun a _ => S.ne _
  have := congrArg Matrix.det key
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_submatrix_equiv_self] at this
  have h2 : D.det * ((classSub c γ M).det * (classSub c (-γ) M).det) = D.det * 1 := by
    linear_combination this
  exact mul_left_cancel₀ hD h2

/-- The determinant of a block diagonal isometry is the determinant of its block on
the class `0`. -/
theorem det_eq_det_classSub_zero {c : Fin d → T} (hc : ∀ a, c a.rev = -c a)
    (hT : ∀ γ : T, γ + γ = 0 → γ = 0) (S : Signs d) {M : Mat d} (hM : Iso S M)
    (hb : Blocks c false M) : M.det = (classSub c 0 M).det := by
  classical
  let F : T → ℂ := fun γ => (classSub c γ M).det
  let b : Fin d → Fin d := fun i => (Finset.univ.filter fun j => c j = c i).min' ⟨i, by simp⟩
  have hb_mem : ∀ i, c (b i) = c i := fun i =>
    (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun j => c j = c i) _)).2
  have hb_eq : ∀ i j, c i = c j → b i = b j := by
    intro i j h
    simp only [b, h]
  have hb_iff : ∀ i j, b i = b j ↔ c i = c j := fun i j =>
    ⟨fun h => by rw [← hb_mem i, h, hb_mem j], hb_eq i j⟩
  have hbb : ∀ i, b (b i) = b i := fun i => hb_eq _ _ (hb_mem i)
  have htri : M.BlockTriangular b := by
    intro i j hij
    by_contra h0
    have e1 := hb i j h0
    simp only [Bool.false_eq_true, ↓reduceIte] at e1
    rw [(hb_iff i j).mpr e1] at hij
    exact lt_irrefl _ hij
  rw [htri.det]
  have hblock : ∀ k ∈ Finset.univ.image b, (M.toSquareBlock b k).det = F (c k) := by
    intro k hk
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hk
    let e : {j // b j = b i} ≃ {j // c j = c (b i)} :=
      { toFun := fun j => ⟨j.1, by rw [hb_mem, ← (hb_iff _ _).mp j.2]⟩
        invFun := fun j => ⟨j.1, by rw [hb_eq _ _ (j.2.trans (hb_mem i)) ]⟩
        left_inv := fun j => rfl
        right_inv := fun j => rfl }
    show _ = (classSub c (c (b i)) M).det
    rw [← Matrix.det_submatrix_equiv_self e]
    rfl
  rw [Finset.prod_congr rfl hblock]
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.image b) (fun k => c k = 0)]
  have hrest : ∏ k ∈ (Finset.univ.image b).filter (fun k => ¬ c k = 0), F (c k) = 1 := by
    refine Finset.prod_involution (fun k _ => b k.rev) ?_ ?_ ?_ ?_
    · intro k _
      show F (c k) * F (c (b k.rev)) = 1
      rw [hb_mem, hc]
      exact det_classSub_mul_neg hc S hM hb (c k)
    · intro k hk _ heq
      have hk0 := (Finset.mem_filter.mp hk).2
      apply hk0
      apply hT
      have e1 : c (b k.rev) = c k := by rw [heq]
      rw [hb_mem, hc] at e1
      have e2 : c k + c k = -c k + c k := by rw [e1]
      rw [e2, neg_add_cancel]
    · intro k hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      rw [hb_mem, hc]
      exact fun h => (Finset.mem_filter.mp hk).2 (neg_eq_zero.mp h)
    · intro k hk
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hk).1
      apply hb_eq
      rw [hc, hb_mem, hc, hb_mem, neg_neg]
  rw [hrest, mul_one]
  rcases Finset.eq_empty_or_nonempty ((Finset.univ.image b).filter (fun k => c k = 0)) with h | h
  · rw [h, Finset.prod_empty]
    have hempty : IsEmpty {a // c a = 0} := ⟨fun a => by
      have hm : b a.1 ∈ (Finset.univ.image b).filter (fun k => c k = 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), by rw [hb_mem, a.2]⟩
      rw [h] at hm
      exact Finset.notMem_empty _ hm⟩
    exact (Matrix.det_isEmpty).symm
  · obtain ⟨k, hk⟩ := h
    have hk0 := (Finset.mem_filter.mp hk).2
    have hsingle : (Finset.univ.image b).filter (fun k => c k = 0) = {k} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hk, fun k' hk' => ?_⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hk').1
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hk).1
      apply hb_eq
      rw [← hb_mem i, ← hb_mem j, hk0]
      exact (Finset.mem_filter.mp hk').2
    rw [hsingle, Finset.prod_singleton, hk0]

end Classes

section Perm

variable {d : ℕ} {T : Type} [AddCommGroup T] [DecidableEq T]

/-- The signed permutation matrix sending `e j` to `σ j • e (π j)`. -/
def sperm (π : Equiv.Perm (Fin d)) (σ : Fin d → ℂ) : Mat d :=
  Matrix.of fun i j => if i = π j then σ j else 0

theorem sperm_apply (π : Equiv.Perm (Fin d)) (σ : Fin d → ℂ) (i j : Fin d) :
    sperm π σ i j = if i = π j then σ j else 0 := rfl

theorem sperm_eq (π : Equiv.Perm (Fin d)) (σ : Fin d → ℂ) :
    sperm π σ = (Matrix.diagonal σ).submatrix π.symm id := by
  ext i j
  simp only [sperm_apply, Matrix.submatrix_apply, id, Matrix.diagonal_apply]
  by_cases h : i = π j
  · subst h; simp
  · have : π.symm i ≠ j := fun e => h (by rw [← e, Equiv.apply_symm_apply])
    simp [h, this]

theorem det_sperm (π : Equiv.Perm (Fin d)) (σ : Fin d → ℂ) :
    (sperm π σ).det = (Equiv.Perm.sign π : ℂ) * ∏ j, σ j := by
  rw [sperm_eq, Matrix.det_permute, Matrix.det_diagonal, Equiv.Perm.sign_symm]

theorem sperm_mulVec (π : Equiv.Perm (Fin d)) (σ : Fin d → ℂ) (v : Fin d → ℂ) (i : Fin d) :
    (sperm π σ *ᵥ v) i = σ (π.symm i) * v (π.symm i) := by
  simp only [Matrix.mulVec, dotProduct, sperm_apply]
  rw [Finset.sum_eq_single (π.symm i)]
  · simp
  · intro j _ hj
    have : i ≠ π j := fun e => hj (by rw [e, Equiv.symm_apply_apply])
    simp [this]
  · simp

theorem iso_sperm (S : Signs d) {π : Equiv.Perm (Fin d)} {σ : Fin d → ℂ}
    (hπ : ∀ a, π a.rev = (π a).rev) (hσ : ∀ a, σ a * σ a.rev * S.s (π a) = S.s a) :
    Iso S (sperm π σ) := by
  rw [iso_iff]
  intro a b
  rw [bil_apply, Finset.sum_eq_single (π a), gramOf_apply]
  · simp only [sperm_apply, ↓reduceIte]
    by_cases hb : b = a.rev
    · subst hb
      rw [hπ]
      simp only [↓reduceIte]
      rw [← hσ a]; ring
    · have : ¬ (π a).rev = π b := by
        rw [← hπ]; exact fun e => hb (π.injective e).symm
      simp [this, hb]
  · intro i _ hi
    simp [sperm_apply, hi]
  · simp

omit [DecidableEq T] in
theorem blocks_sperm {c : Fin d → T} {π : Equiv.Perm (Fin d)} (σ : Fin d → ℂ)
    (hπ : ∀ a, c (π a) = c a) : Blocks c false (sperm π σ) := by
  intro i j h
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [sperm_apply] at h
  split_ifs at h with hij
  · rw [hij, hπ]
  · exact absurd rfl h

end Perm

section Inner

variable {d : ℕ}

/-- The inner coordinates `1, …, d` of `Fin (d + 2)`. -/
def inner (j : Fin d) : Fin (d + 2) := j.castSucc.succ

theorem inner_val (j : Fin d) : (inner j).val = j.val + 1 := rfl

theorem inner_rev (j : Fin d) : (inner j).rev = inner j.rev := by
  ext
  simp only [inner_val, Fin.val_rev]
  have := j.2
  omega

theorem inner_injective : Function.Injective (inner (d := d)) := by
  intro i j h
  have := congrArg Fin.val h
  simp only [inner_val] at this
  exact Fin.ext (by omega)

theorem inner_ne_zero (j : Fin d) : inner j ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp [inner_val] at this

theorem inner_ne_last (j : Fin d) : inner j ≠ Fin.last (d + 1) := by
  intro h
  have := congrArg Fin.val h
  simp only [inner_val, Fin.val_last] at this
  have := j.2
  omega

theorem zero_ne_last : (0 : Fin (d + 2)) ≠ Fin.last (d + 1) := by
  intro h
  have := congrArg Fin.val h
  simp at this

theorem rev_zero : (0 : Fin (d + 2)).rev = Fin.last (d + 1) := by
  ext; simp

theorem rev_last : (Fin.last (d + 1)).rev = 0 := by
  ext; simp

theorem cases_inner (i : Fin (d + 2)) : i = 0 ∨ i = Fin.last (d + 1) ∨ ∃ j, i = inner j := by
  by_cases h0 : i.val = 0
  · left; exact Fin.ext h0
  by_cases h1 : i.val = d + 1
  · right; left; exact Fin.ext h1
  right; right
  refine ⟨⟨i.val - 1, by omega⟩, Fin.ext ?_⟩
  simp only [inner_val]
  omega

theorem sum_inner {M : Type*} [AddCommMonoid M] (F : Fin (d + 2) → M) :
    ∑ i, F i = F 0 + ∑ j, F (inner j) + F (Fin.last (d + 1)) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [inner, Fin.succ_last]
  abel

theorem prod_inner {M : Type*} [CommMonoid M] (F : Fin (d + 2) → M) :
    ∏ i, F i = F 0 * (∏ j, F (inner j)) * F (Fin.last (d + 1)) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
  simp only [inner, Fin.succ_last]
  rw [mul_assoc]

/-- The signs of the form on the inner coordinates. -/
def Signs.inner (S : Signs (d + 2)) : Signs d where
  s j := S.s (AntiForm.inner j)
  ε := S.ε
  ne j := S.ne _
  rev j := by
    show S.s (AntiForm.inner j.rev) = _
    rw [← inner_rev]
    exact S.rev _
  sq := S.sq

theorem gramOf_inner (S : Signs (d + 2)) (a b : Fin d) :
    gramOf S (inner a) (inner b) = gramOf S.inner a b := by
  simp only [gramOf_apply, inner_rev]
  by_cases h : b = a.rev
  · subst h; simp [Signs.inner]
  · have : inner b ≠ inner a.rev := fun e => h (inner_injective e)
    simp only [this, h, ↓reduceIte]

end Inner

section Reduce

variable {d : ℕ}

/-- An isometry with first column `l • e 0` has last row `l⁻¹ • e last`. -/
theorem last_row {S : Signs (d + 2)} {y : Mat (d + 2)} (hy : Iso S y) {l : ℂ} (hl : l ≠ 0)
    (h0 : ∀ i, y i 0 = if i = 0 then l else 0) (j : Fin (d + 2)) :
    y (Fin.last (d + 1)) j = if j = Fin.last (d + 1) then l⁻¹ else 0 := by
  have h1 := congrFun (congrFun hy 0) j
  rw [transpose_mul_gramOf_mul_apply, bil_apply, gramOf_apply, rev_zero] at h1
  rw [Finset.sum_eq_single 0] at h1
  · rw [h0, rev_zero] at h1
    simp only [↓reduceIte] at h1
    have hs := S.ne 0
    split_ifs with hj
    · subst hj
      simp only [↓reduceIte] at h1
      apply eq_inv_of_mul_eq_one_left
      apply mul_left_cancel₀ hs
      linear_combination h1
    · simp only [hj, ↓reduceIte] at h1
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd h (mul_ne_zero hl hs)
      · exact h
  · intro i _ hi
    rw [h0]; simp [hi]
  · simp

/-- The inner block of such an isometry is an isometry of the inner form. -/
theorem iso_submatrix_inner {S : Signs (d + 2)} {y : Mat (d + 2)} (hy : Iso S y) {l : ℂ}
    (hl : ∀ j, y (Fin.last (d + 1)) j = if j = Fin.last (d + 1) then l⁻¹ else 0) :
    Iso S.inner (y.submatrix inner inner) := by
  rw [iso_iff]
  intro a b
  have h1 := congrFun (congrFun hy (inner a)) (inner b)
  rw [transpose_mul_gramOf_mul_apply, bil_apply, gramOf_inner, sum_inner] at h1
  rw [← h1, bil_apply]
  simp only [hl, inner_ne_last, ↓reduceIte, rev_zero, rev_last, mul_zero, zero_mul, zero_add,
    add_zero, inner_rev]
  rfl

/-- The determinant of a matrix with first column `l • e 0` and last row
`l⁻¹ • e last` is the determinant of its inner block. -/
theorem det_submatrix_inner {y : Mat (d + 2)} {l : ℂ} (hl0 : l ≠ 0)
    (h0 : ∀ i, y i 0 = if i = 0 then l else 0)
    (hl : ∀ j, y (Fin.last (d + 1)) j = if j = Fin.last (d + 1) then l⁻¹ else 0) :
    (y.submatrix inner inner).det = y.det := by
  rw [Matrix.det_succ_column_zero, Finset.sum_eq_single 0]
  · rw [Matrix.det_succ_row _ (Fin.last d), Finset.sum_eq_single (Fin.last d)]
    · simp only [Matrix.submatrix_apply, Fin.succ_last, hl, ↓reduceIte, h0, Fin.val_zero,
        pow_zero, one_mul, Fin.succAbove_zero, Fin.succAbove_last, Fin.val_last]
      rw [← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, ← mul_assoc, mul_inv_cancel₀ hl0,
        one_mul]
      rfl
    · intro j _ hj
      simp only [Matrix.submatrix_apply]
      have : j.succ ≠ Fin.last (d + 1) := by
        rw [← Fin.succ_last]; exact fun e => hj (Fin.succ_injective _ e)
      simp [this, hl]
    · simp
  · intro i _ hi
    rw [h0]; simp [hi]
  · simp

end Reduce

section Embed

variable {d : ℕ}

/-- The matrix acting by `A` on the inner coordinates and trivially on `0` and the
last coordinate. -/
def embed (A : Mat d) : Mat (d + 2) := Matrix.of fun i j =>
  if hi : 0 < i.val ∧ i.val ≤ d then
    if hj : 0 < j.val ∧ j.val ≤ d then A ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ else 0
  else if i = j then 1 else 0

theorem embed_inner_inner (A : Mat d) (a b : Fin d) : embed A (inner a) (inner b) = A a b := by
  have h1 : 0 < (inner a).val ∧ (inner a).val ≤ d := by rw [inner_val]; have := a.2; omega
  have h2 : 0 < (inner b).val ∧ (inner b).val ≤ d := by rw [inner_val]; have := b.2; omega
  simp only [embed, Matrix.of_apply]
  rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
  rfl

theorem embed_zero_left (A : Mat d) (j : Fin (d + 2)) :
    embed A 0 j = if j = 0 then 1 else 0 := by
  simp only [embed, Matrix.of_apply, Fin.val_zero, lt_irrefl, false_and, ↓reduceDIte]
  by_cases h : j = 0
  · simp [h]
  · simp [h, Ne.symm h]

theorem embed_last_left (A : Mat d) (j : Fin (d + 2)) :
    embed A (Fin.last (d + 1)) j = if j = Fin.last (d + 1) then 1 else 0 := by
  simp only [embed, Matrix.of_apply, Fin.val_last]
  rw [dite_eq_right_of_eq_false (eq_false (by omega))]
  by_cases h : j = Fin.last (d + 1)
  · simp [h]
  · simp [h, Ne.symm h]

theorem embed_inner_zero (A : Mat d) (a : Fin d) : embed A (inner a) 0 = 0 := by
  have h1 : 0 < (inner a).val ∧ (inner a).val ≤ d := by rw [inner_val]; have := a.2; omega
  have h2 : ¬ (0 < (0 : Fin (d + 2)).val ∧ (0 : Fin (d + 2)).val ≤ d) := by simp
  simp only [embed, Matrix.of_apply]
  rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_of_eq_false (eq_false h2)]

theorem embed_inner_last (A : Mat d) (a : Fin d) : embed A (inner a) (Fin.last (d + 1)) = 0 := by
  have h1 : 0 < (inner a).val ∧ (inner a).val ≤ d := by rw [inner_val]; have := a.2; omega
  have h2 : ¬ (0 < (Fin.last (d + 1)).val ∧ (Fin.last (d + 1)).val ≤ d) := by simp
  simp only [embed, Matrix.of_apply]
  rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_of_eq_false (eq_false h2)]

theorem mul_embed_inner (N : Mat (d + 2)) (A : Mat d) (i : Fin (d + 2)) (b : Fin d) :
    (N * embed A) i (inner b) = ∑ q, N i (inner q) * A q b := by
  rw [Matrix.mul_apply, sum_inner]
  simp only [embed_zero_left, embed_last_left, inner_ne_zero, inner_ne_last, ↓reduceIte,
    embed_inner_inner, mul_zero, zero_add, add_zero]

theorem embed_mul_inner (A : Mat d) (N : Mat (d + 2)) (a : Fin d) (j : Fin (d + 2)) :
    (embed A * N) (inner a) j = ∑ p, A a p * N (inner p) j := by
  rw [Matrix.mul_apply, sum_inner]
  simp only [embed_inner_zero, embed_inner_last, embed_inner_inner, zero_mul, zero_add, add_zero]

theorem embed_mul_zero (A : Mat d) (N : Mat (d + 2)) (j : Fin (d + 2)) :
    (embed A * N) 0 j = N 0 j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single 0]
  · simp [embed_zero_left]
  · intro p _ hp; simp [embed_zero_left, hp]
  · simp

theorem embed_mul_last (A : Mat d) (N : Mat (d + 2)) (j : Fin (d + 2)) :
    (embed A * N) (Fin.last (d + 1)) j = N (Fin.last (d + 1)) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last (d + 1))]
  · simp [embed_last_left]
  · intro p _ hp; simp [embed_last_left, hp]
  · simp

theorem mul_embed_zero (N : Mat (d + 2)) (A : Mat d) (i : Fin (d + 2)) :
    (N * embed A) i 0 = N i 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single 0]
  · simp [embed_zero_left]
  · intro p _ hp
    rcases cases_inner p with rfl | rfl | ⟨q, rfl⟩
    · exact absurd rfl hp
    · simp [embed_last_left]
    · simp [embed_inner_zero]
  · simp

theorem mul_embed_last (N : Mat (d + 2)) (A : Mat d) (i : Fin (d + 2)) :
    (N * embed A) i (Fin.last (d + 1)) = N i (Fin.last (d + 1)) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last (d + 1))]
  · simp [embed_last_left]
  · intro p _ hp
    rcases cases_inner p with rfl | rfl | ⟨q, rfl⟩
    · simp [embed_zero_left]
    · exact absurd rfl hp
    · simp [embed_inner_last]
  · simp

theorem embed_mul (A B : Mat d) : embed (A * B) = embed A * embed B := by
  ext i j
  rcases cases_inner i with rfl | rfl | ⟨a, rfl⟩
  · rw [embed_mul_zero, embed_zero_left, embed_zero_left]
  · rw [embed_mul_last, embed_last_left, embed_last_left]
  · rcases cases_inner j with rfl | rfl | ⟨b, rfl⟩
    · rw [mul_embed_zero, embed_inner_zero, embed_inner_zero]
    · rw [mul_embed_last, embed_inner_last, embed_inner_last]
    · rw [embed_inner_inner, mul_embed_inner, Matrix.mul_apply]
      simp only [embed_inner_inner]

theorem embed_one : embed (1 : Mat d) = 1 := by
  ext i j
  rcases cases_inner i with rfl | rfl | ⟨a, rfl⟩
  · rw [embed_zero_left, Matrix.one_apply]
    by_cases h : j = 0
    · subst h; simp
    · simp [h, Ne.symm h]
  · rw [embed_last_left, Matrix.one_apply]
    by_cases h : j = Fin.last (d + 1)
    · subst h; simp
    · simp [h, Ne.symm h]
  · rcases cases_inner j with rfl | rfl | ⟨b, rfl⟩
    · rw [embed_inner_zero, Matrix.one_apply,
        ite_eq_right_of_eq_false _ _ (eq_false (inner_ne_zero a))]
    · rw [embed_inner_last, Matrix.one_apply,
        ite_eq_right_of_eq_false _ _ (eq_false (inner_ne_last a))]
    · rw [embed_inner_inner, Matrix.one_apply, Matrix.one_apply]
      simp only [inner_injective.eq_iff]

/-- `embed` as a map of invertible matrices. -/
def embedGL (h : GL (Fin d) ℂ) : GL (Fin (d + 2)) ℂ where
  val := embed h.val
  inv := embed (h⁻¹).val
  val_inv := by rw [← embed_mul, Units.mul_inv, embed_one]
  inv_val := by rw [← embed_mul, Units.inv_mul, embed_one]

theorem embedGL_val (h : GL (Fin d) ℂ) : (embedGL h).val = embed h.val := rfl

theorem embedGL_inv_val (h : GL (Fin d) ℂ) : (embedGL h)⁻¹.val = embed (h⁻¹).val := rfl

theorem embed_submatrix (A : Mat d) : (embed A).submatrix inner inner = A := by
  ext a b
  exact embed_inner_inner A a b

theorem embed_col_zero (A : Mat d) (i : Fin (d + 2)) :
    embed A i 0 = if i = 0 then 1 else 0 := by
  rcases cases_inner i with rfl | rfl | ⟨a, rfl⟩
  · simp [embed_zero_left]
  · simp [embed_last_left, (zero_ne_last).symm]
  · simp [embed_inner_zero, inner_ne_zero]

theorem det_embed (A : Mat d) : (embed A).det = A.det := by
  have h := det_submatrix_inner (y := embed A) (l := 1) one_ne_zero (embed_col_zero A)
    (fun j => by rw [embed_last_left, inv_one])
  rw [embed_submatrix] at h
  exact h.symm

theorem iso_embed {S : Signs (d + 2)} {A : Mat d} (hA : Iso S.inner A) : Iso S (embed A) := by
  rw [iso_iff] at hA ⊢
  intro i j
  have col0 : (fun p => embed A p 0) = Pi.single 0 1 := by
    funext p; rw [embed_col_zero]; simp [Pi.single_apply]
  have coll : (fun p => embed A p (Fin.last (d + 1))) = Pi.single (Fin.last (d + 1)) 1 := by
    funext p
    rcases cases_inner p with rfl | rfl | ⟨a, rfl⟩
    · simp [embed_zero_left]
    · simp [embed_last_left]
    · simp [embed_inner_last, inner_ne_last]
  have colin : ∀ b : Fin d, bil S (Pi.single 0 1) (fun p => embed A p (inner b)) = 0 ∧
      bil S (Pi.single (Fin.last (d + 1)) 1) (fun p => embed A p (inner b)) = 0 ∧
      bil S (fun p => embed A p (inner b)) (Pi.single 0 1) = 0 ∧
      bil S (fun p => embed A p (inner b)) (Pi.single (Fin.last (d + 1)) 1) = 0 := by
    intro b
    simp only [bil_single_left, bil_single_right, rev_zero, rev_last, embed_last_left,
      embed_zero_left, inner_ne_zero, inner_ne_last, ↓reduceIte, mul_zero, zero_mul, and_self]
  rcases cases_inner i with rfl | rfl | ⟨a, rfl⟩ <;>
    rcases cases_inner j with rfl | rfl | ⟨b, rfl⟩
  all_goals try first
    | rw [col0, bil_single_single]
    | rw [col0, coll, bil_single_single]
    | rw [coll, col0, bil_single_single]
    | rw [coll, bil_single_single]
  · rw [col0, (colin b).1, gramOf_apply, rev_zero,
      ite_eq_right_of_eq_false _ _ (eq_false (inner_ne_last b))]
  · rw [coll, (colin b).2.1, gramOf_apply, rev_last,
      ite_eq_right_of_eq_false _ _ (eq_false (inner_ne_zero b))]
  · rw [col0, (colin a).2.2.1, gramOf_apply, inner_rev,
      ite_eq_right_of_eq_false _ _ (eq_false (inner_ne_zero _).symm)]
  · rw [coll, (colin a).2.2.2, gramOf_apply, inner_rev,
      ite_eq_right_of_eq_false _ _ (eq_false (inner_ne_last _).symm)]
  · rw [gramOf_inner, ← hA a b, bil_apply, bil_apply, sum_inner]
    simp only [embed_zero_left, embed_last_left, inner_ne_zero, inner_ne_last, ↓reduceIte,
      zero_mul, zero_add, add_zero, inner_rev, embed_inner_inner]
    rfl

theorem blocks_embed {T : Type} [AddCommGroup T] [DecidableEq T] {c : Fin (d + 2) → T}
    {A : Mat d} (hA : Blocks (c ∘ inner) false A) : Blocks c false (embed A) := by
  intro i j h
  simp only [Bool.false_eq_true, ↓reduceIte]
  rcases cases_inner i with rfl | rfl | ⟨a, rfl⟩
  · rw [embed_zero_left] at h
    split_ifs at h with hj
    · rw [hj]
    · exact absurd rfl h
  · rw [embed_last_left] at h
    split_ifs at h with hj
    · rw [hj]
    · exact absurd rfl h
  · rcases cases_inner j with rfl | rfl | ⟨b, rfl⟩
    · exact absurd (embed_inner_zero A a) h
    · exact absurd (embed_inner_last A a) h
    · rw [embed_inner_inner] at h
      have e := hA a b h
      simpa using e

/-- Conjugating a matrix of the shape of `last_row` by `embed` acts on its inner
block, and keeps it upper triangular if the inner block becomes so. -/
theorem upper_embed_conj {y : Mat (d + 2)} {l : ℂ}
    (h0 : ∀ i, y i 0 = if i = 0 then l else 0)
    (hl : ∀ j, y (Fin.last (d + 1)) j = if j = Fin.last (d + 1) then l⁻¹ else 0)
    {A B : Mat d} (h : (B * y.submatrix inner inner * A).IsUpperTriangular) :
    (embed B * y * embed A).IsUpperTriangular := by
  intro i j hij
  rcases cases_inner j with rfl | rfl | ⟨b, rfl⟩
  · rw [mul_embed_zero]
    rcases cases_inner i with rfl | rfl | ⟨a, rfl⟩
    · exact absurd hij (lt_irrefl _)
    · rw [embed_mul_last, h0, ite_eq_right_of_eq_false _ _ (eq_false (zero_ne_last).symm)]
    · rw [embed_mul_inner]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [h0, ite_eq_right_of_eq_false _ _ (eq_false (inner_ne_zero p)), mul_zero]
  · exact absurd hij (not_lt.mpr (Fin.le_last _))
  · rw [mul_embed_inner]
    rcases cases_inner i with rfl | rfl | ⟨a, rfl⟩
    · exact absurd hij (not_lt.mpr (Fin.zero_le _))
    · refine Finset.sum_eq_zero fun q _ => ?_
      rw [embed_mul_last, hl, ite_eq_right_of_eq_false _ _ (eq_false (inner_ne_last q)), zero_mul]
    · have hab : b < a := by
        have h' : (inner b).val < (inner a).val := hij
        rw [inner_val, inner_val] at h'
        exact Fin.lt_def.mpr (by omega)
      have e := h hab
      rw [Matrix.mul_apply] at e
      rw [← e]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [embed_mul_inner, Matrix.mul_apply]
      rfl

end Embed

end AntiForm

end ClassicalAdjoint

end Langlands.Endoscopy.GenericIntertwining
