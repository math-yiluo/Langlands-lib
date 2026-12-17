import Langlands.Endoscopy.Real.RealEllipticWordStatement
import Mathlib.Tactic.NoncommRing

/-! # Matrix filtration for the negative simple coordinates in type D -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticSpin EllipticKostant

namespace EllipticFiltration

abbrev Mat (m : ℕ) := Matrix (Index m) (Index m) ℂ

variable {m : ℕ}

def grade : Index m → ℤ
  | .inl i => EllipticWord.level i
  | .inr i => -EllipticWord.level i

def row : Upper m → Index m
  | (p,false) => .inl (second p)
  | (p,true) => .inr (second p)

def col (a : Upper m) : Index m := .inl (some (first a.1))

theorem gap (a : Upper m) : grade (col a) - grade (row a) =
    EllipticWord.height m (coroot a) := by
  rcases a with ⟨p,b⟩
  rw [EllipticWord.height_coroot]
  cases b <;> simp [grade, row, col]

theorem off_diagonal (a : Upper m) : row a ≠ col a := by
  intro h
  have hpos := EllipticWord.height_pos a
  rw [← gap, h, sub_self] at hpos
  exact lt_irrefl _ hpos

def switch (a : Upper m) : Equiv.Perm (Index m) :=
  Equiv.swap (row a) (col a) * Equiv.swap (row a).swap (col a).swap

/-- Entry support for a filtration by the differences of the degrees. -/
def AtLeast (d : Index m → ℤ) (k : ℤ) (A : Mat m) : Prop :=
  ∀ i j, d i - d j < k → A i j = 0

def Raises (d : Index m → ℤ) (A : Mat m) : Prop := AtLeast d 1 (A - 1)

def Lower (A : Mat m) : Prop := Raises (-grade) A

def Isometry (A : Mat m) : Prop :=
  ∀ i j, ∑ k, A k i * A k.swap j = if i.swap = j then 1 else 0

variable {d : Index m → ℤ} {A B D : Mat m} {p q : ℤ} {i j : Index m}

theorem AtLeast.mul (ha : AtLeast d p A) (hb : AtLeast d q B) :
    AtLeast d (p + q) (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : d i - d k < p
  · rw [ha i k h, zero_mul]
  · rw [hb k j (by omega), mul_zero]

theorem Raises.add_entry (ha : Raises d A) (hb : Raises d B) (hij : d i - d j = 1) :
    (A * B) i j = A i j + B i j := by
  have hne : i ≠ j := by rintro rfl; omega
  have hz := AtLeast.mul ha hb i j (by omega)
  rw [show (A - 1) * (B - 1) = A * B - A - B + 1 by noncomm_ring,
    Matrix.add_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.one_apply_ne hne] at hz
  exact sub_eq_zero.mp (by rw [← sub_sub]; simpa using hz)

theorem mul_at_edge (ha : Raises d A) (hd : AtLeast d p D) (hij : d i - d j = p) :
    (A * D) i j = D i j := by
  have hz := AtLeast.mul ha hd i j (by omega)
  rwa [sub_mul, one_mul, Matrix.sub_apply, sub_eq_zero] at hz

theorem edge_mul (hd : AtLeast d p D) (hb : Raises d B) (hij : d i - d j = p) :
    (D * B) i j = D i j := by
  have hz := AtLeast.mul hd hb i j (by omega)
  rwa [mul_sub, mul_one, Matrix.sub_apply, sub_eq_zero] at hz

theorem Raises.weak (ha : Raises d A) : AtLeast d 0 A := by
  intro i j h
  have hne : i ≠ j := by rintro rfl; omega
  have h' := ha i j (by omega)
  rwa [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero] at h'

theorem section_entry (ha : Raises d A) (hb : Raises d B) (hd : AtLeast d p D)
    (hij : d i - d j = p) : (A * D * B) i j = D i j := by
  have h := ha.weak.mul hd
  rw [zero_add] at h
  exact (edge_mul h hb hij).trans (mul_at_edge ha hd hij)

theorem diagonal_entry (ha : Raises d A) (hb : Raises d B) (hab : A * B = 1)
    (hij : d i - d j = 1) (ev : Index m → ℂ) :
    (A * Matrix.diagonal ev * B) i j = A i j * (ev j - ev i) := by
  have hne : i ≠ j := by rintro rfl; omega
  have he := ha.add_entry hb hij
  rw [hab, Matrix.one_apply_ne hne] at he
  have hd : AtLeast d 0 (Matrix.diagonal ev) := by
    intro x y h
    exact Matrix.diagonal_apply_ne _ (by rintro rfl; omega)
  have h := AtLeast.mul (AtLeast.mul ha hd) hb i j (by omega)
  rw [show (A - 1) * Matrix.diagonal ev * (B - 1) = A * Matrix.diagonal ev * B -
      A * Matrix.diagonal ev - Matrix.diagonal ev * B + Matrix.diagonal ev by noncomm_ring,
      Matrix.add_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.diagonal_apply_ne _ hne,
      Matrix.mul_diagonal, Matrix.diagonal_mul] at h
  rw [show B i j = -A i j from eq_neg_of_add_eq_zero_right he.symm] at h
  linear_combination h

theorem grade_swap (i : Index m) : grade i.swap = -grade i := by
  cases i <;> simp [grade]

theorem Lower.diagonal (hl : Lower A) (i : Index m) : A i i = 1 := by
  have h := hl i i (by omega)
  simpa [sub_eq_zero] using h

theorem Lower.strict (hl : Lower A) (hne : i ≠ j) (h : A i j ≠ 0) :
    grade i < grade j := by
  by_contra! he
  have hz := hl i j (by simp only [Pi.neg_apply]; omega)
  exact h (by simpa [Matrix.one_apply_ne hne] using hz)

theorem Isometry.two_terms (ho : Isometry A) (hl : Lower A) (hne : i ≠ j)
    (h : ∀ k, grade k < -grade i → -grade k < grade j → A k i.swap * A k.swap j = 0) :
    A i j + A j.swap i.swap = 0 := by
  have he := ho i.swap j
  have hne' : i.swap ≠ j.swap := by
    intro hij
    apply hne
    simpa using congrArg Sum.swap hij
  rw [Finset.sum_eq_add_of_mem i.swap j.swap (Finset.mem_univ _) (Finset.mem_univ _) hne'] at he
  · simpa [hl.diagonal, hne] using he
  · rintro k _ ⟨hi,hj⟩
    by_cases h₁ : A k i.swap = 0
    · rw [h₁,zero_mul]
    by_cases h₂ : A k.swap j = 0
    · rw [h₂,mul_zero]
    have hk : k.swap ≠ j := by
      intro e
      exact hj (by simpa using congrArg Sum.swap e)
    exact h k (by simpa [grade_swap] using hl.strict hi h₁)
      (by simpa [grade_swap] using hl.strict hk h₂)

theorem Isometry.mirror_zero (ho : Isometry A) (hl : Lower A)
    (hg : grade j - grade i = 1) (hz : A i j = 0) : A j.swap i.swap = 0 := by
  have hne : i ≠ j := by rintro rfl; omega
  simpa [hz] using ho.two_terms hl hne (fun _ _ _ => by omega)

theorem middle_pair (hi : grade i = 0) (hj : grade j = 0) : j = i ∨ j.swap = i := by
  rcases i with (⟨⟩ | i) | (⟨⟩ | i) <;> rcases j with (⟨⟩ | j) | (⟨⟩ | j) <;>
    simp [grade, EllipticWord.level] at * <;> omega

/-- At the fork, losing the simple entry kills the entry joining the two
opposite axes next to the middle plane. -/
theorem Isometry.opposite_zero (ho : Isometry A) (hl : Lower A)
    (hi : grade i = 0) (hj : grade j = 1) (hz : A i j = 0) : A j.swap j = 0 := by
  have hn : j.swap ≠ j := by
    have h := grade_swap j
    intro he
    rw [he] at h
    omega
  have he : A j.swap j + A j.swap j.swap.swap = 0 := by
    apply ho.two_terms hl hn
    intro k h₁ h₂
    rw [grade_swap] at h₁
    rcases middle_pair (j := k) hi (by omega) with h | h
    · simp [h,hz]
    · rw [h,hz,mul_zero]
  rw [Sum.swap_swap] at he
  linear_combination he / 2

end EllipticFiltration

open EllipticFiltration

/-- Conjugation of the kernel of a simple coordinate by a monomial reflection
preserves the lower triangular condition on the vector representation. -/
def RealEllipticFiltrationStatement : Prop :=
  ∀ (m : ℕ) (a : Upper m), EllipticWord.height m (coroot a) = 1 →
    ∀ A : Mat m, Lower A → EllipticFiltration.Isometry A → A (row a) (col a) = 0 →
    ∀ i j, (A - 1) i j ≠ 0 → grade (switch a i) < grade (switch a j)

namespace EllipticFiltration

variable {m n : ℕ} {A B Q : Mat m} {a : Upper m}

def Monomial (π : Equiv.Perm (Index m)) (Q : Mat m) : Prop :=
  ∃ s : Index m → ℂˣ, ∀ i j, Q (π i) j = if i = j then (s i).val else 0

theorem Monomial.transport {π : Equiv.Perm (Index m)} (hq : Monomial π Q)
    (h : Q * A = B * Q) (i j : Index m) (hij : (A - 1) i j = 0) :
    (B - 1) (π i) (π j) = 0 := by
  obtain ⟨s,hs⟩ := hq
  have he : Q * (A - 1) = (B - 1) * Q := by rw [mul_sub, sub_mul, mul_one, one_mul, h]
  have hq' (k : Index m) : Q k j = if k = π j then (s j).val else 0 := by
    obtain ⟨l,rfl⟩ := π.surjective k
    by_cases hl : l = j <;> simp [hs, hl]
  have hh := congrArg (fun C : Mat m => C (π i) j) he
  simp only [Matrix.mul_apply, hs, hq', ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hij] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_right (s j).ne_zero

theorem Monomial.conjugate (hf : RealEllipticFiltrationStatement)
    (ha : EllipticWord.height m (coroot a) = 1) (hq : Monomial (switch a) Q)
    (h : Q * A = B * Q) (hl : Lower A) (ho : Isometry A) (he : A (row a) (col a) = 0) :
    Lower B := by
  intro i j hij
  obtain ⟨k,rfl⟩ := (switch a).surjective i
  obtain ⟨l,rfl⟩ := (switch a).surjective j
  apply hq.transport h
  by_contra hne
  have hlt := hf m a ha A hl ho he k l hne
  simp only [Pi.neg_apply] at hij
  omega

variable {G : Type*} [Group G] {V : Subgroup G} {ρ : G →* Mat m}

def entry (ρ : G →* Mat m) (a : Upper m) (v : G) := ρ v (row a) (col a)

theorem entry_mul (ha : EllipticWord.height m (coroot a) = 1) {v w : G}
    (hv : Lower (ρ v)) (hw : Lower (ρ w)) : entry ρ a (v*w) = entry ρ a v + entry ρ a w := by
  unfold entry
  rw [map_mul]
  apply Raises.add_entry hv hw
  rw [← gap] at ha
  simp only [Pi.neg_apply]
  omega

def radical (ρ : G →* Mat m) (V : Subgroup G) (a : Upper m)
    (ha : EllipticWord.height m (coroot a) = 1) (hl : ∀ v ∈ V, Lower (ρ v)) : Subgroup G where
  carrier := {v | v ∈ V ∧ entry ρ a v = 0}
  one_mem' := ⟨V.one_mem, by rw [entry,map_one, Matrix.one_apply_ne (off_diagonal a)]⟩
  mul_mem' := by
    rintro v w ⟨hv,hv'⟩ ⟨hw,hw'⟩
    exact ⟨V.mul_mem hv hw,by rw [entry_mul ha (hl v hv) (hl w hw),hv',hw',add_zero]⟩
  inv_mem' := by
    rintro v ⟨hv,hv'⟩
    have h := entry_mul ha (hl v hv) (hl _ (V.inv_mem hv))
    rw [mul_inv_cancel, hv', zero_add] at h
    exact ⟨V.inv_mem hv, by rw [← h,entry,map_one,Matrix.one_apply_ne (off_diagonal a)]⟩

variable {L : Type*} [MulAction G L]

/-- Matrix data for the vector representation along a word of simple walls.
The detection condition is only on conjugates of members of the negative
unipotent group, allowing a central kernel on the full group. -/
structure Model (ρ : G →* Mat m) (U V : Subgroup G) (φ : Fin n → SL →* G)
    (H : Fin (n+1) → L) (Z : L) (a c : Fin n → ℂˣ) (b : EllipticWord.Word m n) where
  matrix : L → Mat m
  equivariant (g : G) (x : L) : matrix (g • x) = ρ g * matrix x * ρ g⁻¹
  positive (u : G) : u ∈ U → Raises grade (ρ u)
  negative (v : G) : v ∈ V → Lower (ρ v)
  preserves (v : G) : v ∈ V → Isometry (ρ v)
  detects (v g : G) : v ∈ V → Lower (ρ (g⁻¹ * v * g)) → g⁻¹ * v * g ∈ V
  pos (i) (t : ℂ) : φ i (upper t) ∈ U
  neg (i) (t : ℂ) : φ i (lower t) ∈ V
  transvection (i) (t : ℂ) : entry ρ (b i).val (φ i (lower t)) = t
  monomial (i) (z : ℂˣ) : Monomial (switch (b i).val) (ρ (φ i (reflection z))⁻¹)
  toral (i : Fin n) : ∃ ev, matrix (H i.castSucc) = Matrix.diagonal ev ∧
    ev (col (b i).val) - ev (row (b i).val) = (a i).val
  bounded : AtLeast grade (-1) (matrix Z)
  pinned (i : Fin n) : matrix Z (row (b i).val) (col (b i).val) = ((c i)⁻¹).val
  fixes (i : Fin n) (z : ℂˣ) : φ i (diagonal z) • H i.castSucc = H i.castSucc
  reflects (i : Fin n) : φ i lift • H i.succ = H i.castSucc

variable {U : Subgroup G} {φ : Fin n → SL →* G} {H : Fin (n+1) → L} {Z : L}
  {a c : Fin n → ℂˣ} {b : EllipticWord.Word m n}

/-- Recover the simple-coordinate package from matrices. -/
def Model.coordinates (D : Model ρ U V φ H Z a c b) (hw : RealEllipticWordStatement)
    (hf : RealEllipticFiltrationStatement) : Coordinates U V φ H Z a c where
  coeff i x := D.matrix x (row (b i).val) (col (b i).val)
  radical i := radical ρ V (b i).val (((hw m).2.1 _).mp (b i).property) D.negative
  pos := D.pos
  neg := D.neg
  decompose := by
    intro i v hv
    let t := entry ρ (b i).val v
    let u := φ i (lower t)
    have hu : u ∈ V := D.neg i t
    have hr := V.mul_mem (V.inv_mem hu) hv
    have h := entry_mul (((hw m).2.1 _).mp (b i).property) (D.negative u hu)
      (D.negative _ hr)
    rw [mul_inv_cancel_left, show entry ρ (b i).val u = entry ρ (b i).val v from
      D.transvection i t] at h
    exact ⟨t,u⁻¹ * v,⟨hr,(add_left_cancel (h.symm.trans (add_zero _).symm))⟩,(mul_inv_cancel_left u v).symm⟩
  conjugate := by
    intro i r hr z
    apply D.detects _ _ hr.1
    refine Monomial.conjugate hf (((hw m).2.1 _).mp (b i).property) (D.monomial i z) ?_
      (D.negative r hr.1) (D.preserves r hr.1) hr.2
    rw [← map_mul, ← map_mul, mul_inv_cancel_right]
  simple := by
    intro i t r hr
    let v := φ i (lower t) * r
    have hv : v ∈ V := V.mul_mem (D.neg i t) hr.1
    have hheight := ((hw m).2.1 _).mp (b i).property
    have he : entry ρ (b i).val v = t := by
      unfold v
      rw [entry_mul hheight (D.negative _ (D.neg i t)) (D.negative _ hr.1),
        D.transvection, hr.2, add_zero]
    obtain ⟨ev,hH,hval⟩ := D.toral i
    rw [D.equivariant, hH]
    have hij : (-grade) (row (b i).val) - (-grade) (col (b i).val) = 1 := by
      rw [← gap] at hheight
      simp only [Pi.neg_apply]
      omega
    rw [diagonal_entry (D.negative v hv) (D.negative _ (V.inv_mem hv))
      (by rw [← map_mul,mul_inv_cancel,map_one]) hij, hval]
    exact congrArg (· * (a i).val) he
  section_coeff := by
    intro i u hu
    have hij : grade (row (b i).val) - grade (col (b i).val) = -1 := by
      have h := ((hw m).2.1 _).mp (b i).property
      rw [← gap] at h
      omega
    rw [D.equivariant, section_entry (D.positive _ hu) (D.positive _ (U.inv_mem hu))
      D.bounded hij, D.pinned]
  fixes := D.fixes
  reflects := D.reflects

end EllipticFiltration

end Langlands.Endoscopy.Real
