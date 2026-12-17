import Langlands.Endoscopy.Real.RealEllipticFiltrationStatement
import Langlands.Endoscopy.Real.RealEllipticBigCellStatement

/-! # Bruhat position from the type D vector representation -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticSpin EllipticWord EllipticFiltration EllipticBigCell EllipticKostant

namespace EllipticPosition

variable {m : ℕ}

def torus (a : Half m → ℂˣ) : Index m → ℂ
  | .inl i => (a i).val
  | .inr i => ((a i)⁻¹).val

def Normalizes (Q : Mat m) : Prop := ∀ a : Half m → ℂˣ, ∃ b : Half m → ℂˣ,
  Q * Matrix.diagonal (torus a) = Matrix.diagonal (torus b) * Q

structure EvenSigned (π : Equiv.Perm (Index m)) : Prop where
  mirror (i) : π i.swap = (π i).swap
  even : Equiv.Perm.sign π = 1

variable {π : Equiv.Perm (Index m)}

theorem EvenSigned.inv (h : EvenSigned π) : EvenSigned π⁻¹ where
  mirror i := by
    apply π.injective
    rw [h.mirror]; simp
  even := (Equiv.Perm.sign_inv π).trans h.even

theorem grade_le (i : Index m) : grade i ≤ m := by
  rcases i with (_ | i) | (_ | i) <;> simp only [EllipticFiltration.grade, level] <;> omega

theorem grade_eq (i : Index m) (j : Fin m) (h : grade i = m - (j.val : ℤ)) :
    i = .inl (some j) := by
  rcases i with (_ | i) | (_ | i) <;> simp only [EllipticFiltration.grade, level] at h
  · omega
  · rw [show i = j from Fin.ext (by omega)]
  all_goals omega

/-- The chains above the two central axes force all ordinary grades. -/
theorem fixed_ordinary (h : EvenSigned π)
    (hs : ∀ a : Upper m, EllipticWord.height m (coroot a) = 1 →
      grade (π (row a)) < grade (π (col a))) (i : Fin m) :
    π (.inl (some i)) = .inl (some i) := by
  let d (j : Fin m) := grade (π (.inl (some j)))
  have step (j k : Fin m) (he : j.val + 1 = k.val) : d k < d j := by
    let p : Pair m := .inl ⟨(j,k),show j < k by omega⟩
    apply hs (p,false)
    rw [height_coroot]
    simp only [p, first, second, level, Bool.false_eq_true, ↓reduceIte]
    omega
  have last (j : Fin m) (he : j.val + 1 = m) : 0 < d j := by
    have hf : grade (π (.inl none)) < d j := by
      apply hs (.inr j,false)
      rw [height_coroot]
      simp only [first, second, level, Bool.false_eq_true, ↓reduceIte]
      omega
    have hg : grade (π (.inl none : Index m).swap) < d j := by
      apply hs (.inr j,true)
      rw [height_coroot]
      simp only [first, second, level, ↓reduceIte]
      omega
    rw [h.mirror, grade_swap] at hg
    omega
  have hu : d i ≤ m - (i.val : ℤ) := by
    generalize hx : i.val = x
    induction x generalizing i with
    | zero => simpa using grade_le (π (.inl (some i)))
    | succ x ih =>
      let j : Fin m := ⟨x,by omega⟩
      have hh := ih j rfl
      have ht := step j i hx.symm
      omega
  have hl : m - (i.val : ℤ) ≤ d i := by
    clear hu
    generalize hx : m - i.val = x
    induction x using Nat.strong_induction_on generalizing i with
    | h x ih =>
      by_cases he : i.val + 1 = m
      · have hh := last i he
        omega
      let j : Fin m := ⟨i.val+1,by omega⟩
      have hj : j.val = i.val+1 := rfl
      have hh := ih (m-j.val) (by omega) j rfl
      have ht := step i j hj.symm
      omega
  exact grade_eq _ i (hu.antisymm hl)

theorem EvenSigned.fixed (h : EvenSigned π)
    (hf : ∀ i : Fin m, π (.inl (some i)) = .inl (some i)) : π = 1 := by
  have hg (i : Fin m) : π (.inr (some i)) = .inr (some i) := by
    change π (Sum.swap (.inl (some i))) = _
    rw [h.mirror, hf]; rfl
  have hl : π (.inl none) = .inl none ∨ π (.inl none) = .inr none := by
    rcases he : π (.inl none) with (_ | i) | (_ | i)
    · exact Or.inl rfl
    · have := π.injective (he.trans (hf i).symm)
      simp at this
    · exact Or.inr rfl
    · have := π.injective (he.trans (hg i).symm)
      contradiction
  have hr : π (.inr none) = (π (.inl none)).swap := h.mirror (.inl none)
  rcases hl with hl | hl
  · ext x
    rcases x with (_ | i) | (_ | i) <;> simp [hf, hg, hr, hl]
  have hp : π = Equiv.swap (.inl none) (.inr none) := by
    ext x
    rcases x with (_ | i) | (_ | i) <;> simp [hf, hg, hr, hl, Equiv.swap_apply_def]
  have he := h.even
  rw [hp, Equiv.Perm.sign_swap (by simp)] at he
  exact False.elim ((by decide : (-1 : ℤˣ) ≠ 1) he)

end EllipticPosition

open EllipticPosition

/-- The split torus normalizer acts by even signed permutations on vector weights. -/
def RealEllipticPositionStatement : Prop :=
  ∀ (m : ℕ) (Q : Mat m), EllipticFiltration.Isometry Q → Q.det = 1 → Normalizes Q →
    ∃ π : Equiv.Perm (Index m), EvenSigned π ∧ Monomial π Q

namespace EllipticPosition

open EllipticSplitting

variable {m : ℕ} {π : Equiv.Perm (Index m)} {A B Q : Mat m}

/-- A lower triangular Lie element has no entry between distinct axes of the same grade. -/
def Triangular (A : Mat m) : Prop := ∀ i j, i ≠ j → A i j ≠ 0 → grade i < grade j

theorem triangular (ha : Lower A) (hb : Lower B) (e : Index m → ℂ) :
    Triangular (A * Matrix.diagonal e * B) := by
  intro i j hij h
  rw [Matrix.mul_apply] at h
  obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.mul_diagonal] at hk
  have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hk).1).1
  have h2 := (mul_ne_zero_iff.mp hk).2
  by_cases hik : i = k
  · subst k; exact hb.strict hij h2
  by_cases hkj : k = j
  · subst k; exact ha.strict hij h1
  exact (ha.strict hik h1).trans (hb.strict hkj h2)

theorem position (hp : EvenSigned π) (hq : Monomial π Q) (he : Q * A = B * Q)
    (ha : Triangular A)
    (hb : ∀ a : Upper m, EllipticWord.height m (coroot a) = 1 → B (row a) (col a) ≠ 0) :
    π = 1 := by
  apply inv_eq_one.mp
  apply hp.inv.fixed
  apply fixed_ordinary hp.inv
  intro a h
  have hne := off_diagonal a
  apply ha _ _ ((π⁻¹).injective.ne hne)
  intro hz
  have ht := hq.transport he (π⁻¹ (row a)) (π⁻¹ (col a)) (by
    rw [Matrix.sub_apply, Matrix.one_apply_ne ((π⁻¹).injective.ne hne), hz, sub_zero])
  apply hb a h
  simpa [Matrix.one_apply_ne hne] using ht

variable {G : Type*} [Group G] {ρ : G →* Mat m} {ι : Point (X m) →* G}

/-- Vector representation and its diagonal torus, allowing a central kernel. -/
structure VectorTorus (ρ : G →* Mat m) (ι : Point (X m) →* G) : Prop where
  isometry (g) : EllipticFiltration.Isometry (ρ g)
  special (g) : (ρ g).det = 1
  weights (t) : ρ (ι t) = Matrix.diagonal (torus (project t))
  kernel (g) : ρ g = 1 → g ∈ ι.range

theorem project_surjective [NeZero m] (hs : RealEllipticSpinStatement.{0}) :
    Function.Surjective (project (m := m)) := by
  intro a
  let z : ℂˣ := ∏ i, a i
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (z : ℂ) zero_lt_two
  have hy0 : y ≠ 0 := fun h => z.ne_zero (hy.symm.trans (by simp [h]))
  have hy' : Units.mk0 y hy0 ^ 2 = z := Units.ext (by simpa using hy)
  obtain ⟨t,ht,_⟩ := (hs m ℂˣ a (Units.mk0 y hy0)).mp hy'
  exact ⟨t,funext ht.1⟩

theorem VectorTorus.normalizes [NeZero m] (t : VectorTorus ρ ι)
    (hs : RealEllipticSpinStatement.{0}) {g : G} (hg : g ∈ Subgroup.normalizer ι.range) :
    Normalizes (ρ g) := by
  intro a
  obtain ⟨x,rfl⟩ := project_surjective hs a
  obtain ⟨y,hy⟩ := (Subgroup.mem_normalizer_iff.mp hg (ι x)).mp ⟨x,rfl⟩
  refine ⟨project y,?_⟩
  rw [← t.weights, ← t.weights, hy, ← map_mul, ← map_mul, inv_mul_cancel_right]

theorem diagonal_form (hi : EllipticFiltration.Isometry Q) (hq : Monomial 1 Q) :
    ∃ a : Half m → ℂˣ, Q = Matrix.diagonal (torus a) := by
  obtain ⟨s,hs⟩ := hq
  change ∀ i j, Q i j = if i = j then (s i).val else 0 at hs
  have h (i : Half m) : s (.inr i) = (s (.inl i))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    apply Units.ext
    simpa [hs, ite_mul, Finset.sum_ite_eq'] using hi (.inr i) (.inl i)
  refine ⟨fun i => s (.inl i),?_⟩
  ext i j
  by_cases hij : i = j
  · subst j; cases i <;> simp [hs,torus,h]
  simp [hs, hij]

theorem VectorTorus.toral [NeZero m] (t : VectorTorus ρ ι)
    (hs : RealEllipticSpinStatement.{0}) {g : G} (hq : Monomial 1 (ρ g)) : g ∈ ι.range := by
  obtain ⟨a,ha⟩ := diagonal_form (t.isometry g) hq
  obtain ⟨x,rfl⟩ := project_surjective hs a
  have h := t.kernel (g * (ι x)⁻¹) (by rw [map_mul, ha, ← t.weights, ← map_mul, mul_inv_cancel, map_one])
  simpa using ι.range.mul_mem h (show ι x ∈ ι.range from ⟨x,rfl⟩)

variable {L : Type*} [MulAction G L] {U V D : Subgroup G} {matrix : L → Mat m}

/-- The vector realization of the two radicals and of the Lie algebra action. -/
structure Realization (ρ : G →* Mat m) (U V : Subgroup G) (matrix : L → Mat m) : Prop where
  faithful : Function.Injective matrix
  equivariant (g : G) (x : L) : matrix (g • x) = ρ g * matrix x * ρ g⁻¹
  positive (u : G) : u ∈ U → Raises grade (ρ u)
  negative (v : G) : v ∈ V → Lower (ρ v)
  detects (v g : G) : v ∈ V → Lower (ρ (g⁻¹ * v * g)) → g⁻¹ * v * g ∈ V

variable {H Z : L} {e : Index m → ℂ}

theorem Realization.lower (r : Realization ρ U V matrix) (hh : matrix H = Matrix.diagonal e)
    {v : G} (hv : v ∈ V) : Triangular (matrix (v • H)) := by
  rw [r.equivariant, hh]
  exact triangular (r.negative v hv) (r.negative _ (V.inv_mem hv)) _

theorem Realization.upper (r : Realization ρ U V matrix)
    (hz : AtLeast grade (-1) (matrix Z))
    (hp : ∀ a : Upper m, EllipticWord.height m (coroot a) = 1 → matrix Z (row a) (col a) ≠ 0)
    {u : G} (hu : u ∈ U) (a : Upper m) (ha : EllipticWord.height m (coroot a) = 1) :
    matrix (u • Z) (row a) (col a) ≠ 0 := by
  have he : grade (row a) - grade (col a) = -1 := by rw [← gap] at ha; omega
  rw [r.equivariant, section_entry (r.positive _ hu) (r.positive _ (U.inv_mem hu)) hz he]
  exact hp a ha

theorem Realization.mul (r : Realization ρ U V matrix) (g : G) (x : L) :
    ρ g * matrix x = matrix (g • x) * ρ g := by
  rw [r.equivariant, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

theorem Realization.diagonal_fixes (r : Realization ρ U V matrix)
    (hh : matrix H = Matrix.diagonal e) {g : G} {f : Index m → ℂ}
    (hg : ρ g = Matrix.diagonal f) : g • H = H := by
  apply r.faithful
  rw [r.equivariant, hh, hg, Matrix.diagonal_mul_diagonal,
    show (fun i => f i * e i) = (fun i => e i * f i) from funext (fun _ => mul_comm _ _), ← Matrix.diagonal_mul_diagonal,
    ← hg, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

theorem Realization.normalize_negative (r : Realization ρ U V matrix) {v g : G}
    (hv : v ∈ V) (hq : Monomial 1 (ρ g)) : g * v * g⁻¹ ∈ V := by
  have he : ρ g * ρ v = ρ (g * v * g⁻¹) * ρ g := by
    rw [← map_mul, ← map_mul, inv_mul_cancel_right]
  have hl : Lower (ρ (g * v * g⁻¹)) := by
    intro i j hij
    exact hq.transport he i j (r.negative v hv i j hij)
  simpa only [inv_inv] using r.detects v g⁻¹ hv (by simpa only [inv_inv] using hl)

/-- A negative Kostant section intersects a toral orbit only through the open cell. -/
theorem Realization.normalize [NeZero m] (r : Realization ρ U V matrix)
    (t : VectorTorus ρ ι) (hs : RealEllipticSpinStatement.{0}) (hn : RealEllipticPositionStatement)
    (hd : D ≤ Subgroup.normalizer ι.range) (cover : OppositeCover U D V)
    (hh : matrix H = Matrix.diagonal e) (hz : AtLeast grade (-1) (matrix Z))
    (hp : ∀ a : Upper m, EllipticWord.height m (coroot a) = 1 → matrix Z (row a) (col a) ≠ 0)
    {g : G} (he : g • H = Z) :
    ∃ x : G, Normalized U V x ∧ x • H = Z ∧ ∃ y, g = x * ι y := by
  obtain ⟨u,hu,d,v,hv,rfl⟩ := cover g
  have h : d.val • (v • H) = u⁻¹ • Z := by
    rw [← he, mul_smul, mul_smul, inv_smul_smul]
  obtain ⟨π,hπ,hq⟩ := hn m _ (t.isometry d.val) (t.special d.val)
    (t.normalizes hs (hd d.property))
  have hi := r.mul d.val (v • H)
  rw [h] at hi
  have hπ' := position hπ hq hi (r.lower hh hv) (r.upper hz hp (U.inv_mem hu))
  subst π
  obtain ⟨a,ha⟩ := diagonal_form (t.isometry d.val) hq
  have hf := r.diagonal_fixes hh ha
  obtain ⟨y,hy⟩ := t.toral hs hq
  refine ⟨u * (d.val * v * d.val⁻¹),⟨_,hu,_,r.normalize_negative hv hq,rfl⟩,?_,y,?_⟩
  · rw [mul_smul, mul_smul, inv_smul_eq_iff.mpr hf.symm, ← mul_smul, ← mul_assoc, he]
  rw [hy]; group

end EllipticPosition

end Langlands.Endoscopy.Real
