import Langlands.Endoscopy.Real.RealEllipticWordStatement

/-! # The simple walls of the upper type D chamber -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticSpin

namespace EllipticWord

variable {m : ℕ}

private abbrev headCoord (p : Pair m) : Half m := some (first p)

private theorem level_nonneg (x : Half m) : 0 ≤ level x := by
  cases x <;> simp only [level] <;> omega

private theorem level_injective : Function.Injective (level (m := m)) := by
  intro x y h
  cases x <;> cases y <;> simp only [level] at h <;> simp <;> omega

private theorem ordered (p : Pair m) : level (second p) < level (headCoord p) := by
  have h := height_pos (p, false)
  rw [height_coroot] at h
  exact sub_pos.mp h

private theorem pair_of_levels {x y : Half m} (h : level y < level x) :
    ∃ p : Pair m, headCoord p = x ∧ second p = y := by
  cases x with
  | none => exact False.elim ((level_nonneg y).not_gt h)
  | some i =>
    cases y with
    | none => exact ⟨.inr i, rfl, rfl⟩
    | some j =>
      simp only [level] at h
      exact ⟨.inl ⟨(i,j), show i < j by omega⟩, rfl, rfl⟩

private theorem pair_ext {p q : Pair m} (h : headCoord p = headCoord q)
    (k : second p = second q) : p = q := by
  rcases p with ⟨⟨i,j⟩, hij⟩ | i <;> rcases q with ⟨⟨u,v⟩, huv⟩ | u <;>
    simp [headCoord, first, second] at h k <;> subst_vars <;> rfl

private theorem coroot_head (p : Pair m) (b : Bool) : (coroot (p,b)).val (headCoord p) = 1 := by
  cases b <;> simp [coroot, headCoord, distinct p]

private theorem coroot_second (p : Pair m) (b : Bool) :
    (coroot (p,b)).val (second p) = if b then 1 else -1 := by
  cases b <;> simp [coroot, (distinct p).symm]

private theorem support {p : Pair m} {b : Bool} {x : Half m} (h : (coroot (p,b)).val x ≠ 0) :
    x = headCoord p ∨ x = second p := by
  by_contra! hx
  unfold headCoord at hx
  cases b <;> simp [coroot, hx.1, hx.2] at h

private theorem first_level_le {p q : Pair m} {b c : Bool}
    (h : coroot (p,b) = coroot (q,c)) : level (headCoord p) ≤ level (headCoord q) := by
  have hne : (coroot (q,c)).val (headCoord p) ≠ 0 := by rw [← h, coroot_head]; decide
  rcases support hne with e | e
  · exact le_of_eq (congrArg level e)
  · rw [e]; exact (ordered q).le

/-- In the upper chamber, a coroot determines its ordered pair and its sign. -/
theorem coroot_injective : Function.Injective (coroot (m := m)) := by
  rintro ⟨p,b⟩ ⟨q,c⟩ h
  have hf := level_injective (le_antisymm (first_level_le h) (first_level_le h.symm))
  have hne : (coroot (q,c)).val (second p) ≠ 0 := by
    rw [← h, coroot_second]
    cases b <;> decide
  have hs := (support hne).resolve_left (by rw [← hf]; exact (distinct p).symm)
  obtain rfl := pair_ext hf hs
  have he := congrArg (fun v : Y m => v.val (second p)) h
  simp only [coroot_second] at he
  cases b <;> cases c <;> simp at he ⊢

/-- A gap permits inserting the coordinate just after the first one. -/
private theorem adjacent {p : Pair m} {b : Bool} (h : Simple (p,b)) :
    level (headCoord p) = level (second p) + 1 := by
  have hp := ordered p
  have hn := level_nonneg (second p)
  by_contra hgap
  have hl : level (headCoord p) = m - ((first p).val : ℤ) := rfl
  let k : Fin m := ⟨(first p).val + 1, by omega⟩
  have hk : level (some k) = level (headCoord p) - 1 := by
    simp only [level, k]
    omega
  obtain ⟨q,hq,hq'⟩ := pair_of_levels (show level (second p) < level (some k) by omega)
  let r : Pair m := .inl ⟨(first p, k), Nat.lt_succ_self _⟩
  apply h
  refine ⟨(r,false), (q,b), Subtype.ext ?_⟩
  unfold headCoord at hq
  have hr : first r = first p := rfl
  have hr' : second r = some k := rfl
  cases b <;> simp only [Submodule.coe_add, coroot, hr, hr', hq, hq'] <;> abel

/-- A sum ending before the last coordinate splits through that last coordinate. -/
private theorem last_of_simple_sum {p : Pair m} (h : Simple (p,true)) : level (second p) = 0 := by
  rcases p with ⟨⟨i,j⟩,hij⟩ | i
  · exfalso
    apply h
    refine ⟨(.inr i,false), (.inr j,true), Subtype.ext ?_⟩
    simp only [Submodule.coe_add, coroot, first, second]
    abel
  · rfl

/-- The indecomposable positive coroots have height one and conversely. -/
theorem simple_iff_height_one (i : Upper m) : Simple i ↔ height m (coroot i) = 1 := by
  constructor
  · rcases i with ⟨p,b⟩
    intro h
    have ha := adjacent h
    unfold headCoord at ha
    rw [height_coroot]
    cases b
    · exact sub_eq_iff_eq_add.mpr (ha.trans (add_comm _ _))
    · have := last_of_simple_sum h
      simp [ha, this]
  · rintro h ⟨j,k,e⟩
    rw [e, map_add] at h
    have := height_pos j
    have := height_pos k
    omega

/- Individual coordinate vectors live in the ambient lattice. -/
private abbrev unitVec (x : Half m) : Half m → ℤ := Pi.single x 1

private theorem coroot_val (p : Pair m) (b : Bool) : (coroot (p,b)).val =
    if b then unitVec (headCoord p) + unitVec (second p)
    else unitVec (headCoord p) - unitVec (second p) := by
  cases b <;> rfl

private def ambient (p : Pair m) (b : Bool) : (Half m → ℤ) →+ (Half m → ℤ) where
  toFun v := v - (if b then v (headCoord p) + v (second p)
    else v (headCoord p) - v (second p)) • (coroot (p,b)).val
  map_zero' := by simp
  map_add' v w := by cases b <;> simp [add_smul, sub_smul] <;> abel

private theorem reflection_val (p : Pair m) (b : Bool) (v : Y m) :
    (reflection (p,b) v).val = ambient p b v.val := by
  cases b <;> rfl

private theorem ambient_unit (p : Pair m) (b : Bool) (x : Half m) :
    ambient p b (unitVec x) =
      if b = true ∧ (x = headCoord p ∨ x = second p) then
        -unitVec (Equiv.swap (headCoord p) (second p) x)
      else unitVec (Equiv.swap (headCoord p) (second p) x) := by
  by_cases hx : x = headCoord p
  · subst x
    cases b <;> simp [ambient, unitVec, coroot, headCoord, (distinct p).symm]
  by_cases hy : x = second p
  · subst x
    cases b <;> simp [ambient, unitVec, coroot, headCoord, distinct p]
  simp [ambient, unitVec, hx, hy, Ne.symm hx, Ne.symm hy, Equiv.swap_apply_def]

private theorem level_swap (p : Pair m) (x : Half m) :
    level (Equiv.swap (headCoord p) (second p) x) =
      if level x = level (headCoord p) then level (second p)
      else if level x = level (second p) then level (headCoord p) else level x := by
  simp only [Equiv.swap_apply_def, level_injective.eq_iff]
  split_ifs <;> rfl

/-- Swapping consecutive coordinates reverses only the swapped pair. -/
private theorem swap_ordered {p q : Pair m} {b : Bool} (h : Simple (p,b)) (hne : q ≠ p) :
    level (Equiv.swap (headCoord p) (second p) (second q)) <
      level (Equiv.swap (headCoord p) (second p) (headCoord q)) := by
  have ha := adjacent h
  have hq := ordered q
  have hdiff : ¬ (level (headCoord q) = level (headCoord p) ∧ level (second q) = level (second p)) :=
    fun he => hne (pair_ext (level_injective he.1) (level_injective he.2))
  rw [level_swap, level_swap]
  split_ifs <;> omega

/-- For a simple sum, only the final pair can start at a coordinate that changes sign. -/
private theorem ambient_head {p q : Pair m} {b : Bool} (h : Simple (p,b)) (hne : q ≠ p) :
    ambient p b (unitVec (headCoord q)) = unitVec (Equiv.swap (headCoord p) (second p) (headCoord q)) := by
  rw [ambient_unit, ite_eq_right]
  rintro ⟨rfl,he⟩
  have ha := adjacent h
  have hz := last_of_simple_sum h
  have hq := ordered q
  have hn := level_nonneg (second q)
  rcases he with he | he
  · apply hne
    exact pair_ext he (level_injective (by rw [he] at hq; omega))
  · rw [he] at hq
    omega

/-- A wall reflection sends each other upper coroot to an upper coroot. -/
theorem permutes (m : ℕ) : Permutes m := by
  rintro ⟨⟨p,b⟩,h⟩ ⟨q,c⟩ hne
  change (q,c) ≠ (p,b) at hne
  change ∃ j, reflection (p,b) (coroot (q,c)) = coroot j
  by_cases he : q = p
  · subst q
    have hz : root (p,b) (coroot (p,c)) = 0 := by
      cases b <;> cases c <;> simp [root, axis, coroot, distinct p, (distinct p).symm] at hne ⊢
    refine ⟨(p,c), ?_⟩
    change reflectIn (p,b) (coroot (p,c)) = _
    rw [reflectIn, hz, zero_smul, sub_zero]
  obtain ⟨r,hr,hr'⟩ := pair_of_levels (swap_ordered h he)
  let flip := b = true ∧ (second q = headCoord p ∨ second q = second p)
  refine ⟨(r, if flip then !c else c), Subtype.ext ?_⟩
  rw [reflection_val, coroot_val, coroot_val, hr, hr']
  have hs := ambient_unit p b (second q)
  by_cases hf : flip
  · rw [ite_eq_left hf] at hs ⊢
    cases c <;> simp [ambient_head h he, hs, sub_eq_add_neg]
  · rw [ite_eq_right hf] at hs ⊢
    cases c <;> simp [ambient_head h he, hs]

end EllipticWord

open EllipticWord

/-- The wall properties used in the type D inversion sequence. -/
theorem realEllipticWord : RealEllipticWordStatement :=
  fun m => ⟨coroot_injective, simple_iff_height_one, permutes m⟩

end Langlands.Endoscopy.Real
