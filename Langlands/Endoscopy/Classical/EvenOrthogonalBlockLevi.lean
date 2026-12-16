import Langlands.Endoscopy.Classical.EvenOrthogonalParabolicStatement
import Langlands.Endoscopy.Classical.EvenOrthogonalComponentProof
import Langlands.Endoscopy.Classical.EvenOrthogonalPairNormalizer
import Langlands.Endoscopy.Classical.EvenOrthogonalStandardFlagProof

/-! # Even orthogonal Levi factors with residual binary plane -/

noncomputable section
namespace Langlands.Endoscopy.EvenOrthogonal
namespace BlockLevi

open EpsilonHermitianForm
open scoped _root_.Matrix

variable {m : ℕ} {F : Type*} [Field F] {d : Fˣ} (c : Cuts m)

/-! ### The cut intervals and the residual coordinates -/

private abbrev Slots := Σ b : c.ends, Fin (c.width b)

private theorem before {a b : c.ends} (h : a.val < b.val) : a.val ≤ c.start b :=
  Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨a.property, h⟩)

private theorem end_le (b : c.ends) : b.val ≤ c.last := Finset.le_sup (f := id) b.property

private theorem bound (p : Slots c) : c.start p.1 + p.2.val < p.1.val := by
  have h : p.2.val < p.1.val - c.start p.1 := p.2.isLt
  omega

private def place (p : Slots c) : Fin m :=
  ⟨c.start p.1 + p.2.val, (bound c p).trans_le (c.bounds _ p.1.property).2⟩

private theorem place_lt (p : Slots c) : (place c p).val < c.last :=
  (bound c p).trans_le (end_le c p.1)

private theorem place_inj : Function.Injective (place c) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  have hi := bound c ⟨a,i⟩
  have hj := bound c ⟨b,j⟩
  have he := congrArg Fin.val h
  simp only [place] at hi hj he
  rcases lt_trichotomy a.val b.val with hl|heq|hl
  · have := before c hl
    omega
  · obtain rfl : a = b := Subtype.ext heq
    obtain rfl : i = j := Fin.ext (by omega)
    rfl
  · have := before c hl
    omega

private def tail (i : Fin (m - c.last)) : Fin m := ⟨c.last + i.val, by omega⟩

private theorem disjoint (p : Slots c) (i : Fin (m - c.last)) : place c p ≠ tail c i := by
  intro h
  have := place_lt c p
  rw [h] at this
  simp [tail] at this

private theorem tail_inj : Function.Injective (tail c) := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

private theorem covered (i : Fin m) : (∃ p, place c p = i) ∨ ∃ j, tail c j = i := by
  by_cases hi : c.last ≤ i.val
  · exact .inr ⟨⟨i.val - c.last, by omega⟩, Fin.ext (Nat.add_sub_of_le hi)⟩
  left
  let s := c.ends.filter (i.val < ·)
  have hs : s.Nonempty := by
    by_contra hn
    exact hi (Finset.sup_le fun k hk => le_of_not_gt fun h =>
      hn ⟨k, Finset.mem_filter.mpr ⟨hk,h⟩⟩)
  have hb := Finset.mem_filter.mp (s.min'_mem hs)
  let b : c.ends := ⟨s.min' hs, hb.1⟩
  have hm : c.start b ≤ i.val := by
    apply Finset.sup_le
    intro j hj
    obtain ⟨hj, hj'⟩ := Finset.mem_filter.mp hj
    exact le_of_not_gt fun h => hj'.not_ge (s.min'_le _ (Finset.mem_filter.mpr ⟨hj,h⟩))
  have h : i.val < b.val := hb.2
  refine ⟨⟨b, ⟨i.val - c.start b, ?_⟩⟩, Fin.ext (Nat.add_sub_of_le hm)⟩
  unfold Cuts.width
  omega

private def partition : Slots c ⊕ Fin (m - c.last) ≃ Fin m :=
  Equiv.ofBijective (Sum.elim (place c) (tail c)) (by
    constructor
    · rintro (p|i) (q|j) h
      · exact congrArg Sum.inl (place_inj c h)
      · exact (disjoint c p j h).elim
      · exact (disjoint c q i h.symm).elim
      · exact congrArg Sum.inr (tail_inj c h)
    · intro i
      rcases covered c i with ⟨p,rfl⟩ | ⟨j,rfl⟩
      · exact ⟨.inl p,rfl⟩
      · exact ⟨.inr j,rfl⟩)

/-- The left vector index for `true` and the right vector index for `false`. -/
private def axis (t : Bool) (i : Fin m) : Index m :=
  if t then .inl (some i) else .inr (some i)

private def addr (t : Bool) (p : Slots c) := axis t (place c p)

private theorem addr_inj (t : Bool) : Function.Injective (addr c t) := by
  intro p q h
  apply place_inj c
  cases t <;> simpa [addr, axis] using h

private theorem separate (t : Bool) (p q : Slots c) : addr c t p ≠ addr c (!t) q := by
  cases t <;> simp [addr, axis]

private theorem outside (t : Bool) (p : Slots c) (i : Index (m - c.last)) :
    addr c t p ≠ c.shift i := by
  rcases i with (_|i) | (_|i) <;> cases t <;>
    simp [addr, axis, Cuts.shift] <;> exact disjoint c p i

private theorem shift_inj : Function.Injective c.shift := by
  rintro ((_ | i) | (_ | i)) ((_ | j) | (_ | j)) h <;>
    simp [Cuts.shift, Fin.ext_iff] at h ⊢ <;> assumption

private def order : (Slots c ⊕ Slots c ⊕ Index (m - c.last)) ≃ Index m :=
  Equiv.ofBijective (Sum.elim (addr c true) (Sum.elim (addr c false) c.shift)) (by
    constructor
    · rintro (p|q|i) (r|s|j) h
      · exact congrArg Sum.inl (addr_inj c true h)
      · exact (separate c true p s h).elim
      · exact (outside c true p j h).elim
      · exact (separate c false q r h).elim
      · exact congrArg (Sum.inr ∘ Sum.inl) (addr_inj c false h)
      · exact (outside c false q j h).elim
      · exact (outside c true r i h.symm).elim
      · exact (outside c false s i h.symm).elim
      · exact congrArg (Sum.inr ∘ Sum.inr) (shift_inj c h)
    · rintro ((_ | i) | (_ | i))
      · exact ⟨.inr (.inr (.inl none)), rfl⟩
      · rcases covered c i with ⟨p,rfl⟩ | ⟨j,rfl⟩
        · exact ⟨.inl p,rfl⟩
        · exact ⟨.inr (.inr (.inl (some j))),rfl⟩
      · exact ⟨.inr (.inr (.inr none)), rfl⟩
      · rcases covered c i with ⟨p,rfl⟩ | ⟨j,rfl⟩
        · exact ⟨.inr (.inl p),rfl⟩
        · exact ⟨.inr (.inr (.inr (some j))),rfl⟩)

omit [Field F] in
private theorem coords {x y : Space m F}
    (h : ∀ t, x ∘ addr c t = y ∘ addr c t) (k : x ∘ c.shift = y ∘ c.shift) : x = y := by
  funext i
  obtain ⟨p,rfl⟩ := (order c).surjective i
  rcases p with (p|q|j)
  · exact congrFun (h true) p
  · exact congrFun (h false) q
  · exact congrFun k j

private theorem split_pair (x y : Space m F) :
    pairing m d x y = ((x ∘ addr c true) ⬝ᵥ (y ∘ addr c false) +
      (x ∘ addr c false) ⬝ᵥ (y ∘ addr c true)) +
      pairing (m - c.last) d (x ∘ c.shift) (y ∘ c.shift) := by
  unfold pairing
  rw [← (partition c).sum_comp, Fintype.sum_sum_type, Finset.sum_add_distrib, add_assoc]
  rfl

private theorem read_axis (t : Bool) (i : Fin m) (x : Space m F) :
    pairing m d x (Pi.single (axis (!t) i) 1) = x (axis t i) := by
  cases t <;> simp [pairing, axis, Pi.single_apply]

/-! ### The prescribed vector formula in block coordinates -/

private def diag (a : c.Blocks F) : Matrix (Slots c) (Slots c) F :=
  Matrix.blockDiagonal' fun b => (a b).val

private theorem diag_mul (a a' : c.Blocks F) : diag c (a * a') = diag c a * diag c a' :=
  Matrix.blockDiagonal'_mul (fun b => (a b).val) (fun b => (a' b).val)

private theorem diag_one : diag c (1 : c.Blocks F) = 1 := Matrix.blockDiagonal'_one

private def side (t : Bool) (a : c.Blocks F) : Matrix (Slots c) (Slots c) F :=
  if t then diag c a else (diag c a⁻¹)ᵀ

private theorem side_mul (t : Bool) (a a' : c.Blocks F) :
    side c t (a * a') = side c t a * side c t a' := by
  cases t <;> simp [side, mul_inv_rev, diag_mul]

private theorem side_one (t : Bool) : side c t (1 : c.Blocks F) = 1 := by
  cases t <;> simp [side, diag_one]

private def put {I : Type} [Fintype I] (f : I → Index m) (y : I → F) : Space m F :=
  ∑ i, Pi.single (f i) (y i)

private theorem get_put {I : Type} [Fintype I] {f : I → Index m} (hf : Function.Injective f)
    (y : I → F) (i : I) : put f y (f i) = y i := by
  rw [put, Finset.sum_apply, Fintype.sum_eq_single i, Pi.single_eq_same]
  exact fun j hj => Pi.single_eq_of_ne (fun h => hj (hf h.symm)) _

private theorem miss_put {I : Type} [Fintype I] {f : I → Index m} (y : I → F) (j : Index m)
    (hj : ∀ i, j ≠ f i) : put f y j = 0 := by
  simp [put, Finset.sum_apply, hj]

private theorem side_row (a : c.Blocks F) (t : Bool) (x : Slots c → F)
    (b : c.ends) (i : Fin (c.width b)) :
    (side c t a *ᵥ x) ⟨b,i⟩ = ∑ j : Fin (c.width b),
      (if t then (a b).val i j else ((a b)⁻¹).val j i) * x ⟨b,j⟩ := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_eq_single b]
  · cases t <;> simp [side, diag]
  · intro k hk
    apply Finset.sum_eq_zero
    intro j _
    cases t <;> simp [side, diag, Matrix.blockDiagonal'_apply_ne _ _ _ hk,
      Matrix.blockDiagonal'_apply_ne _ _ _ hk.symm]

private theorem block_formula (a : c.Blocks F) (h : full (m - c.last) d) (x : Space m F) :
    c.blockAction a h x =
      (put (addr c true) (side c true a *ᵥ (x ∘ addr c true)) +
       put (addr c false) (side c false a *ᵥ (x ∘ addr c false))) +
      put c.shift (h.val (x ∘ c.shift)) := by
  unfold Cuts.blockAction Cuts.pairedAction put
  congr 1
  rw [Fintype.sum_sigma, Fintype.sum_sigma, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have l (j : Fin (c.width b)) : Cuts.leftAxis m (0 : F) (c.start b + j.val) =
      Pi.single (addr c true ⟨b,j⟩) 1 := by
    rw [Cuts.leftAxis, dite_eq_left (show c.start b + j.val < m from (place c ⟨b,j⟩).isLt)]; rfl
  have r (j : Fin (c.width b)) : Cuts.rightAxis m (0 : F) (c.start b + j.val) =
      Pi.single (addr c false ⟨b,j⟩) 1 := by
    rw [Cuts.rightAxis, dite_eq_left (show c.start b + j.val < m from (place c ⟨b,j⟩).isLt)]; rfl
  have pl (j : Fin (c.width b)) : pairing m d x (Pi.single (addr c true ⟨b,j⟩) 1) =
      x (addr c false ⟨b,j⟩) := read_axis false _ _
  have pr (j : Fin (c.width b)) : pairing m d x (Pi.single (addr c false ⟨b,j⟩) 1) =
      x (addr c true ⟨b,j⟩) := read_axis true _ _
  simp only [l, r, pl, pr, side_row, Finset.sum_add_distrib, ← Finset.sum_smul]
  funext k
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
    ite_true, Bool.false_eq_true, ite_false, mul_one, mul_zero, Function.comp_apply]

private theorem on_side (a : c.Blocks F) (h : full (m - c.last) d) (x : Space m F) (t : Bool) :
    c.blockAction a h x ∘ addr c t = side c t a *ᵥ (x ∘ addr c t) := by
  rw [block_formula]
  funext p
  rw [Function.comp_apply, Pi.add_apply, Pi.add_apply, miss_put _ _ (outside c t p), add_zero]
  cases t
  · rw [miss_put (f := addr c true) _ _ (separate c false p), zero_add, get_put (addr_inj c false)]
  · rw [miss_put (f := addr c false) _ _ (separate c true p), add_zero, get_put (addr_inj c true)]

private theorem on_rest (a : c.Blocks F) (h : full (m - c.last) d) (x : Space m F) :
    c.blockAction a h x ∘ c.shift = h.val (x ∘ c.shift) := by
  rw [block_formula]
  funext i
  rw [Function.comp_apply, Pi.add_apply, Pi.add_apply,
    miss_put _ _ (fun p => (outside c true p i).symm),
    miss_put _ _ (fun p => (outside c false p i).symm), zero_add, zero_add, get_put (shift_inj c)]

/-! ### The orthogonal action and its reflection -/

private theorem duality (a : c.Blocks F) (x y : Slots c → F) :
    (side c true a *ᵥ x) ⬝ᵥ (side c false a *ᵥ y) = x ⬝ᵥ y := by
  change (diag c a *ᵥ x) ⬝ᵥ ((diag c a⁻¹)ᵀ *ᵥ y) = _
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
    ← diag_mul, inv_mul_cancel, diag_one, Matrix.one_mulVec]

private theorem isometry (a : c.Blocks F) (h : full (m - c.last) d) (x y : Space m F) :
    pairing m d (c.blockAction a h x) (c.blockAction a h y) = pairing m d x y := by
  rw [split_pair c, split_pair c x y]
  simp only [on_side, on_rest, duality]
  rw [dotProduct_comm (side c false a *ᵥ _), duality, dotProduct_comm (y ∘ addr c true)]
  exact congrArg (_ + ·) (h.property _ _)

private theorem action_mul (a b : c.Blocks F) (h k : full (m - c.last) d) (x : Space m F) :
    c.blockAction (a * b) (h * k) x = c.blockAction a h (c.blockAction b k x) := by
  apply coords c
  · intro t
    rw [on_side, on_side, on_side, side_mul, Matrix.mulVec_mulVec]
  · rw [on_rest, on_rest, on_rest]; rfl

private theorem action_one (x : Space m F) :
    c.blockAction 1 (1 : full (m - c.last) d) x = x := by
  apply coords c
  · intro t
    rw [on_side, side_one, Matrix.one_mulVec]
  · rw [on_rest]; rfl

private def act (a : c.Blocks F) (h : full (m - c.last) d) : full m d :=
  ⟨{ toFun := c.blockAction a h
     invFun := c.blockAction a⁻¹ h⁻¹
     left_inv := by
       intro x
       rw [← action_mul, inv_mul_cancel, inv_mul_cancel, action_one]
     right_inv := by
       intro x
       rw [← action_mul, mul_inv_cancel, mul_inv_cancel, action_one]
     map_add' := by
       intro x y
       apply coords c
       · intro t
         rw [on_side, Pi.add_comp, Pi.add_comp, on_side, on_side, Matrix.mulVec_add]
       · rw [on_rest, Pi.add_comp, Pi.add_comp, on_rest, on_rest, map_add]
     map_smul' := by
       intro r x
       apply coords c
       · intro t
         rw [on_side, Pi.smul_comp, Pi.smul_comp, on_side, Matrix.mulVec_smul]; rfl
       · rw [on_rest, Pi.smul_comp, Pi.smul_comp, on_rest, map_smul]; rfl },
    isometry c a h⟩

private theorem act_mul (a b : c.Blocks F) (h k : full (m - c.last) d) :
    act c (a * b) (h * k) = act c a h * act c b k :=
  Subtype.ext (LinearEquiv.ext (action_mul c a b h k))

private theorem act_eps : act c 1 (epsilon (m - c.last) d) = epsilon m d := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  change c.blockAction _ _ x = reflect m F x
  apply coords c
  · intro t
    rw [on_side, side_one, Matrix.one_mulVec]
    funext p
    cases t <;> simp [addr, axis, reflect]
  · rw [on_rest]
    change reflect _ F _ = _
    funext i
    rcases i with (_|i)|(_|i) <;> simp [reflect, Cuts.shift]

/-! ### Injectivity and determinant cancellation -/

private theorem entry (g : full m d) (i j : Index m) :
    matrix g i j = g.val (Pi.single j 1) i := LinearMap.toMatrix'_apply _ _ _

private theorem restrict_single {I : Type} [DecidableEq I] {f : I → Index m}
    (hf : Function.Injective f) (p : I) :
    (Pi.single (f p) 1 : Space m F) ∘ f = Pi.single p 1 := by
  funext i
  simp [Pi.single_apply, hf.eq_iff]

private theorem omit_single {I : Type} {f : I → Index m} {j : Index m} (hj : ∀ i, f i ≠ j) :
    (Pi.single j 1 : Space m F) ∘ f = 0 := by
  funext i
  simp [hj]

private def part (t : Bool) (g : full m d) := (matrix g).submatrix (addr c t) (addr c t)

private def rest (g : full m d) := (matrix g).submatrix c.shift c.shift

private theorem part_act (t : Bool) (a : c.Blocks F) (h : full (m - c.last) d) :
    part c t (act c a h) = side c t a := by
  ext p q
  rw [part, Matrix.submatrix_apply, entry]
  change (c.blockAction a h _ ∘ addr c t) p = _
  rw [on_side, restrict_single (addr_inj c t), Matrix.mulVec_single_one]; rfl

private theorem rest_act (a : c.Blocks F) (h : full (m - c.last) d) :
    rest c (act c a h) = matrix h := by
  ext i j
  rw [rest, Matrix.submatrix_apply, entry, entry]
  change (c.blockAction a h _ ∘ c.shift) i = _
  rw [on_rest, restrict_single (shift_inj c)]

private theorem matrix_apply (g : full m d) (x : Space m F) : matrix g *ᵥ x = g.val x :=
  LinearMap.toMatrix'_mulVec _ _

private theorem act_inj {a b : c.Blocks F} {h k : full (m - c.last) d}
    (he : act c a h = act c b k) : a = b ∧ h = k := by
  have e := congrArg (part c true) he
  rw [part_act, part_act] at e
  have er := congrArg (rest c) he
  rw [rest_act, rest_act] at er
  constructor
  · have heq : (fun i => (a i).val) = (fun i => (b i).val) := Matrix.blockDiagonal'_injective e
    exact funext fun i => Units.ext (congrFun heq i)
  · apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    rw [← matrix_apply, ← matrix_apply, er]

private theorem det_triangular {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (M : Matrix (I ⊕ J) (I ⊕ J) F) (h : M.toBlocks₂₁ = 0) :
    M.det = M.toBlocks₁₁.det * M.toBlocks₂₂.det := by
  have he := Matrix.fromBlocks_toBlocks M
  rw [h] at he
  exact (congrArg Matrix.det he.symm).trans (Matrix.det_fromBlocks_zero₂₁ _ _ _)

private theorem act_lower (a : c.Blocks F) (h : full (m - c.last) d) (t : Bool)
    (i : Index (m - c.last)) (p : Slots c) :
    matrix (act c a h) (c.shift i) (addr c t p) = 0 := by
  rw [entry]
  change (c.blockAction a h _ ∘ c.shift) i = _
  rw [on_rest, omit_single (fun j => (outside c t p j).symm), map_zero]; rfl

private theorem act_det (a : c.Blocks F) (h : full (m - c.last) d) :
    det m d (act c a h) = det (m - c.last) d h := by
  let M := (matrix (act c a h)).submatrix (order c) (order c)
  have h₁ : M.toBlocks₂₁ = 0 := by
    ext (q | i) p
    · change matrix (act c a h) (addr c false q) (addr c true p) = 0
      rw [entry]
      change (c.blockAction a h _ ∘ addr c false) q = _
      rw [on_side,
        omit_single (j := addr c true p) (f := addr c false) (fun j => separate c false j p),
        Matrix.mulVec_zero]; rfl
    · exact act_lower c a h true i p
  have h₂ : M.toBlocks₂₂.toBlocks₂₁ = 0 := by
    ext i p
    exact act_lower c a h false i p
  apply Units.ext
  rw [← matrix_det, ← matrix_det, ← Matrix.det_submatrix_equiv_self (order c),
    det_triangular M h₁, det_triangular M.toBlocks₂₂ h₂]
  change (part c true (act c a h)).det * ((part c false (act c a h)).det *
    (rest c (act c a h)).det) = _
  rw [part_act, part_act, rest_act]
  change (diag c a).det * ((diag c a⁻¹)ᵀ.det * (matrix h).det) = _
  rw [Matrix.det_transpose, ← mul_assoc, ← Matrix.det_mul, ← diag_mul,
    mul_inv_cancel, diag_one, Matrix.det_one, one_mul]

/-! ### Preservation of the two common flags -/

private def layer (F : Type*) [Field F] (t : Bool) (b : c.ends) :=
  Submodule.span F {x : Space m F | ∃ p : Slots c, p.1.val ≤ b.val ∧ x = Pi.single (addr c t p) 1}

private theorem layer_eq (F : Type*) [Field F] (t : Bool) (b : c.ends) :
    layer c F t b = if t then flag m F b.val else oppositeFlag m F b.val := by
  have e : {x : Space m F | ∃ p : Slots c, p.1.val ≤ b.val ∧ x = Pi.single (addr c t p) 1} =
      {x : Space m F | ∃ i : Fin m, i.val < b.val ∧ x = Pi.single (axis t i) 1} := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨place c p, (bound c p).trans_le hp, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases covered c i with ⟨p,rfl⟩ | ⟨j,rfl⟩
      · refine ⟨p, le_of_not_gt fun h => ?_, rfl⟩
        exact hi.not_ge ((before c h).trans (Nat.le_add_right _ p.2.val))
      · exact (hi.not_ge ((end_le c b).trans (Nat.le_add_right _ j.val))).elim
  unfold layer
  rw [e]
  cases t <;> rfl

private def common (d : Fˣ) : Subgroup (full m d) :=
  ⨅ t : Bool, ⨅ b : c.ends, (form m d).siegelParabolic (layer c F t b)

private theorem mem_common (g : full m d) : g ∈ common c d ↔
    ∀ t (b : c.ends), g ∈ (form m d).siegelParabolic (layer c F t b) := by
  simp only [common, Subgroup.mem_iInf]

private theorem side_zero (t : Bool) (a : c.Blocks F) (p q : Slots c) (h : p.1 ≠ q.1) :
    side c t a p q = 0 := by
  cases t
  · exact Matrix.blockDiagonal'_apply_ne (fun b => ((a⁻¹) b).val) q.2 p.2 h.symm
  · exact Matrix.blockDiagonal'_apply_ne (fun b => (a b).val) p.2 q.2 h

private theorem act_single (a : c.Blocks F) (h : full (m - c.last) d) (t : Bool) (q : Slots c) :
    c.blockAction a h (Pi.single (addr c t q) 1) =
      put (addr c t) ((side c t a).col q) := by
  have he : ∀ p, addr c (!t) p ≠ addr c t q := fun p => (separate c t q p).symm
  rw [block_formula, omit_single (fun i => (outside c t q i).symm), map_zero]
  have zero {I : Type} [Fintype I] (f : I → Index m) : put f (0 : I → F) = 0 := by
    simp [put]
  rw [zero, add_zero]
  cases t <;> simp only [Bool.not_false, Bool.not_true] at he
  · rw [omit_single he, Matrix.mulVec_zero, zero, zero_add,
      restrict_single (addr_inj c false), Matrix.mulVec_single_one]
  · rw [omit_single he, Matrix.mulVec_zero, zero, add_zero,
      restrict_single (addr_inj c true), Matrix.mulVec_single_one]

private theorem act_common (a : c.Blocks F) (h : full (m - c.last) d) : act c a h ∈ common c d := by
  rw [mem_common]
  intro t b
  apply mem_siegelParabolic_of_le
  intro x hx
  unfold layer at hx
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx
  | mem x hx =>
    obtain ⟨q,hq,rfl⟩ := hx
    change c.blockAction a h _ ∈ _
    rw [act_single, put]
    apply Submodule.sum_mem
    intro p _
    by_cases hp : p.1 = q.1
    · have hm : (Pi.single (addr c t p) 1 : Space m F) ∈ layer c F t b :=
        Submodule.subset_span ⟨p, hp.symm ▸ hq, rfl⟩
      simpa only [← Pi.single_smul', smul_eq_mul, mul_one] using
        Submodule.smul_mem _ ((side c t a).col q p) hm
    · rw [Matrix.col_apply, side_zero c t a p q hp, Pi.single_zero]
      exact Submodule.zero_mem _

/-! ### Vanishing of the off-diagonal blocks for a simultaneous stabilizer -/

variable {g : full m d}

private theorem column_zero (hg : g ∈ common c d) (t : Bool) (q : Slots c) (i : Index m)
    (hi : ∀ p : Slots c, p.1.val ≤ q.1.val → i ≠ addr c t p) :
    matrix g i (addr c t q) = 0 := by
  have hm : (Pi.single (addr c t q) 1 : Space m F) ∈ layer c F t q.1 :=
    Submodule.subset_span ⟨q, le_rfl, rfl⟩
  have he : ∀ x ∈ layer c F t q.1, x i = 0 := by
    intro x hx
    unfold layer at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p,hp,rfl⟩ := hx
      exact Pi.single_eq_of_ne (hi p hp) _
    | zero => rfl
    | add x y _ _ hx hy => simp [hx, hy]
    | smul r x _ hx => simp [hx]
  rw [entry]
  exact he _ (apply_mem_of_mem_siegelParabolic ((mem_common c g).mp hg t q.1) hm)

private theorem lower_zero (hg : g ∈ common c d) (t : Bool) (i : Index (m - c.last))
    (q : Slots c) : matrix g (c.shift i) (addr c t q) = 0 :=
  column_zero c hg t q _ fun p _ => (outside c t p i).symm

private theorem cross_zero (hg : g ∈ common c d) (t : Bool) (p q : Slots c) :
    matrix g (addr c t p) (addr c (!t) q) = 0 :=
  column_zero c hg _ q _ fun r _ => separate c t p r

private theorem pair_inv (g : full m d) (x y : Space m F) :
    pairing m d (g.val x) y = pairing m d x ((g⁻¹).val y) := by
  have h : pairing m d (g.val x) (g.val ((g⁻¹).val y)) = pairing m d x ((g⁻¹).val y) :=
    g.property _ _
  rwa [isometryGroup_coe_inv_apply] at h

/-- Pair one column against a dual axis and transfer the isometry to the other side. -/
private theorem entry_dual (g : full m d) (t : Bool) (p q : Slots c) :
    matrix g (addr c t p) (addr c t q) = matrix g⁻¹ (addr c (!t) q) (addr c (!t) p) := by
  rw [entry, entry]
  unfold addr
  rw [← read_axis (d := d) t (place c p) (g.val (Pi.single (axis t (place c q)) 1)), pair_inv]
  cases t <;> simp [pairing, axis, Pi.single_apply]

private theorem upper_zero (hg : g ∈ common c d) (t : Bool) (p : Slots c)
    (i : Index (m - c.last)) : matrix g (addr c t p) (c.shift i) = 0 := by
  rw [entry, addr, ← read_axis (d := d) t (place c p) (g.val (Pi.single (c.shift i) 1)), pair_inv]
  have hz : (g⁻¹).val (Pi.single (axis (!t) (place c p)) 1) ∘ c.shift = 0 := by
    funext j
    exact (entry g⁻¹ _ _).symm.trans (lower_zero c ((common c d).inv_mem hg) (!t) j p)
  rw [split_pair c, hz, omit_single (outside c true · i), omit_single (outside c false · i)]
  simp [pairing]

private theorem later_zero (hg : g ∈ common c d) (t : Bool) (p q : Slots c)
    (h : q.1.val < p.1.val) : matrix g (addr c t p) (addr c t q) = 0 := by
  refine column_zero c hg t q _ fun r hr he => ?_
  exact h.not_ge ((addr_inj c t he).symm ▸ hr)

private theorem off_zero (hg : g ∈ common c d) (t : Bool) (p q : Slots c) (h : p.1 ≠ q.1) :
    part c t g p q = 0 := by
  rcases lt_or_gt_of_ne (mt Subtype.ext h : p.1.val ≠ q.1.val) with hl|hl
  · rw [part, Matrix.submatrix_apply, entry_dual]
    exact later_zero c ((common c d).inv_mem hg) (!t) q p hl
  · exact later_zero c hg t p q hl

private theorem expand (g : full m d) (x : Space m F) (i : Index m) :
    g.val x i = (∑ p, matrix g i (addr c true p) * x (addr c true p)) +
      ((∑ p, matrix g i (addr c false p) * x (addr c false p)) +
        ∑ j, matrix g i (c.shift j) * x (c.shift j)) := by
  rw [← matrix_apply, Matrix.mulVec, dotProduct, ← (order c).sum_comp,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  rfl

private theorem part_apply (hg : g ∈ common c d) (t : Bool) (x : Space m F) :
    g.val x ∘ addr c t = part c t g *ᵥ (x ∘ addr c t) := by
  funext p
  rw [Function.comp_apply, expand c]
  have h := cross_zero c hg t p
  cases t <;> simp only [Bool.not_false, Bool.not_true] at h <;>
    simp only [h, upper_zero c hg, zero_mul, Finset.sum_const_zero, add_zero, zero_add] <;> rfl

private theorem rest_apply (hg : g ∈ common c d) (x : Space m F) :
    g.val x ∘ c.shift = rest c g *ᵥ (x ∘ c.shift) := by
  funext i
  rw [Function.comp_apply, expand c]
  simp only [lower_zero c hg, zero_mul, Finset.sum_const_zero, zero_add]
  rfl

/-! ### Reconstruction of the GL factors and residual isometry -/

private def small (g : full m d) (b : c.ends) : Matrix (Fin (c.width b)) (Fin (c.width b)) F :=
  (part c true g).submatrix (fun i => ⟨b,i⟩) (fun j => ⟨b,j⟩)

private theorem reassemble (hg : g ∈ common c d) :
    Matrix.blockDiagonal' (small c g) = part c true g := by
  ext ⟨b,i⟩ ⟨b',j⟩
  by_cases e : b = b'
  · subst b'
    rw [Matrix.blockDiagonal'_apply_eq]; rfl
  · rw [Matrix.blockDiagonal'_apply_ne (small c g) i j e, off_zero c hg true ⟨b,i⟩ ⟨b',j⟩ e]

private theorem small_inv (hg : g ∈ common c d) (b : c.ends) :
    small c g⁻¹ b * small c g b = 1 := by
  have hi := (common c d).inv_mem hg
  have he : part c true g⁻¹ * part c true g = 1 := by
    apply Matrix.mulVec_injective
    funext y
    have hy : put (addr c true) y ∘ addr c true = y := funext (get_put (addr_inj c true) y)
    rw [Matrix.one_mulVec, ← hy, ← Matrix.mulVec_mulVec, ← part_apply c hg,
      ← part_apply c hi, isometryGroup_coe_inv_apply']
  have hm : (fun b => small c g⁻¹ b * small c g b) = 1 := by
    apply Matrix.blockDiagonal'_injective
    rw [Matrix.blockDiagonal'_mul, reassemble c hi, reassemble c hg, he, Matrix.blockDiagonal'_one]
  exact congrFun hm b

private def linearBlocks (hg : g ∈ common c d) : c.Blocks F := fun b =>
  ⟨small c g b, small c g⁻¹ b,
    by simpa only [inv_inv] using small_inv c ((common c d).inv_mem hg) b,
    small_inv c hg b⟩

private theorem recovered_side (hg : g ∈ common c d) (t : Bool) :
    side c t (linearBlocks c hg) = part c t g := by
  cases t
  · change (Matrix.blockDiagonal' (small c g⁻¹))ᵀ = _
    rw [reassemble c ((common c d).inv_mem hg)]
    ext p q
    exact (entry_dual c g false p q).symm
  · exact reassemble c hg

private theorem rest_inv (hg : g ∈ common c d) (x : Space (m - c.last) F) :
    rest c g⁻¹ *ᵥ (rest c g *ᵥ x) = x := by
  have hx : put c.shift x ∘ c.shift = x := funext (get_put (shift_inj c) x)
  rw [← hx, ← rest_apply c hg, ← rest_apply c ((common c d).inv_mem hg),
    isometryGroup_coe_inv_apply']

private theorem rest_isometry (hg : g ∈ common c d) (x y : Space (m - c.last) F) :
    pairing (m - c.last) d (rest c g *ᵥ x) (rest c g *ᵥ y) = pairing (m - c.last) d x y := by
  have hr (z : Space (m - c.last) F) : put c.shift z ∘ c.shift = z :=
    funext (get_put (shift_inj c) z)
  have hz (t : Bool) (z : Space (m - c.last) F) : put c.shift z ∘ addr c t = 0 :=
    funext fun p => miss_put _ _ (outside c t p)
  have he : pairing m d (g.val (put c.shift x)) (g.val (put c.shift y)) =
      pairing m d (put c.shift x) (put c.shift y) := g.property _ _
  rw [split_pair c, split_pair c (put c.shift x)] at he
  simpa only [part_apply c hg, rest_apply c hg, hr, hz, Matrix.mulVec_zero,
    zero_dotProduct, zero_add] using he

private def residual (hg : g ∈ common c d) : full (m - c.last) d :=
  ⟨{ toFun := (rest c g).mulVec
     invFun := (rest c g⁻¹).mulVec
     left_inv := rest_inv c hg
     right_inv := by
       intro x
       simpa only [inv_inv] using rest_inv c ((common c d).inv_mem hg) x
     map_add' := Matrix.mulVec_add _
     map_smul' := fun r x => Matrix.mulVec_smul _ r x }, rest_isometry c hg⟩

private theorem recover (hg : g ∈ common c d) :
    act c (linearBlocks c hg) (residual c hg) = g := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  change c.blockAction _ _ _ = g.val x
  apply coords c
  · intro t
    rw [on_side, recovered_side, part_apply c hg]
  · rw [on_rest, rest_apply c hg]; rfl

/-! ### The connected and extended Levi subgroups -/

private theorem erased (s : StandardFlag m d) :
    s.eraseWing.connectedM = special m d ⊓ common s.cuts d := by
  ext g
  simp only [StandardFlag.connectedM, StandardFlag.connectedP, Subgroup.mem_inf,
    Subgroup.mem_iInf, StandardFlag.spaces, StandardFlag.oppositeSpaces,
    StandardFlag.eraseWing, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq,
    Option.not_mem_none, false_and, exists_false, or_false, mem_common]
  constructor
  · rintro ⟨⟨hg,hl⟩,hr⟩
    refine ⟨hg, fun t b => ?_⟩
    rw [layer_eq]
    cases t
    · exact hr _ ⟨b.val,b.property,rfl⟩
    · exact hl _ ⟨b.val,b.property,rfl⟩
  · rintro ⟨hg,h⟩
    refine ⟨⟨hg, ?_⟩, ?_⟩
    · rintro V ⟨i,hi,rfl⟩
      simpa only [layer_eq, ite_true] using h true ⟨i,hi⟩
    · rintro V ⟨i,hi,rfl⟩
      simpa only [layer_eq, Bool.false_eq_true, ite_false] using h false ⟨i,hi⟩

private theorem adjoin {H : Subgroup (full m d)}
    (hn : TwoComponents (pairNormalizer m d) (standardTorus m d))
    (ht : standardTorus m d ≤ H) (he : epsilon m d ∈ H) : pairNormalizer m d ≤ H := by
  intro g hg
  rcases (hn.2.2 g).mp hg with ht'|⟨k,hk,rfl⟩
  · exact ht ht'
  · exact H.mul_mem (ht hk) he

universe u

private theorem identify (flags : StandardFlagStatement.{u})
    {F : Type u} [Field F] [CharZero F] {d : Fˣ} (s : StandardFlag m d)
    (hs : s.wing = none ∨ s.cuts.last = m)
    (hn : TwoComponents (pairNormalizer m d) (standardTorus m d)) :
    s.connectedM = special m d ⊓ common s.cuts d ∧ s.levi = common s.cuts d := by
  obtain ⟨_, _, _, ht, hp, _, hflip, herase⟩ := flags F m d s
  have hm : s.connectedM = special m d ⊓ common s.cuts d := by
    rw [← erased]
    rcases hs with h|h
    · have he : s.eraseWing = s := by simp [StandardFlag.eraseWing, ← h]
      rw [he]
    · exact (herase h).2
  have hmc : s.connectedM ≤ common s.cuts d := hm.trans_le inf_le_right
  have hstable : s.Stable := by
    refine adjoin hn (ht.trans (inf_le_left.trans Subgroup.le_normalizer)) ?_
    rw [Subgroup.mem_normalizer_iff_map_conj_eq]
    exact hp.trans (hflip.mpr hs).symm
  have he : epsilon m d ∈ common s.cuts d := by
    rw [← act_eps s.cuts]
    exact act_common _ _ _
  refine ⟨hm, ?_⟩
  rw [StandardFlag.levi, StandardFlag.extend, ite_eq_left hstable]
  refine le_antisymm (sup_le hmc (adjoin hn (ht.trans hmc) he)) ?_
  intro g hg
  by_cases h : g ∈ special m d
  · exact Subgroup.mem_sup_left (hm.symm ▸ (show g ∈ special m d ⊓ common s.cuts d from ⟨h,hg⟩))
  obtain ⟨k, rfl⟩ := (det_neg_one_iff g).mp ((notMem_special_iff g).mp h)
  have hk : k.val ∈ s.connectedM := by
    rw [hm]
    exact ⟨k.property, (Subgroup.mul_mem_cancel_right (common s.cuts d) he).mp hg⟩
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hk) (Subgroup.mem_sup_right hn.2.1)

private theorem products (s : StandardFlag m d)
    (hm : s.connectedM = special m d ⊓ common s.cuts d) (hl : s.levi = common s.cuts d) :
    (∃ e : (s.cuts.Blocks F × special (m - s.cuts.last) d) ≃* s.connectedM,
      ∀ a h x, (e (a,h)).val.val x = s.cuts.blockAction a h.val x) ∧
    (∃ e : (s.cuts.Blocks F × full (m - s.cuts.last) d) ≃* s.levi,
      (∀ a h x, (e (a,h)).val.val x = s.cuts.blockAction a h x) ∧
      (∀ a h, det m d (e (a,h)).val = det (m - s.cuts.last) d h) ∧
      (e (1, epsilon (m - s.cuts.last) d)).val = epsilon m d) := by
  rw [hm, hl]
  let c := s.cuts
  constructor
  · have mem (a : c.Blocks F) (h : special (m - c.last) d) :
        act c a h.val ∈ special m d ⊓ common c d := by
      refine ⟨?_, act_common _ _ _⟩
      change det m d (act c a h.val) = 1
      rw [act_det]
      exact h.property
    let f : (c.Blocks F × special (m - c.last) d) →* ↥(special m d ⊓ common c d) :=
      MonoidHom.mk' (fun p => ⟨_, mem p.1 p.2⟩)
        (fun p q => Subtype.ext (act_mul c p.1 q.1 p.2.val q.2.val))
    have bij : Function.Bijective f := by
      constructor
      · intro p q he
        obtain ⟨ha,hb⟩ := act_inj c (a := p.1) (b := q.1) (h := p.2.val) (k := q.2.val)
          (congrArg Subtype.val he)
        exact Prod.ext ha (Subtype.ext hb)
      · rintro ⟨g,hs,hg⟩
        have hs' : residual c hg ∈ special (m - c.last) d := by
          rw [special, MonoidHom.mem_ker, ← act_det c (linearBlocks c hg), recover]
          exact hs
        exact ⟨(linearBlocks c hg, ⟨_,hs'⟩), Subtype.ext (recover c hg)⟩
    exact ⟨MulEquiv.ofBijective f bij, fun _ _ _ => rfl⟩
  · let f : (c.Blocks F × full (m - c.last) d) →* common c d :=
      MonoidHom.mk' (fun p => ⟨_, act_common c p.1 p.2⟩)
        (fun p q => Subtype.ext (act_mul c p.1 q.1 p.2 q.2))
    have bij : Function.Bijective f := by
      constructor
      · intro p q he
        obtain ⟨ha,hb⟩ := act_inj c (a := p.1) (b := q.1) (h := p.2) (k := q.2)
          (congrArg Subtype.val he)
        exact Prod.ext ha hb
      · rintro ⟨g,hg⟩
        exact ⟨(linearBlocks c hg, residual c hg), Subtype.ext (recover c hg)⟩
    exact ⟨MulEquiv.ofBijective f bij, fun _ _ _ => rfl, act_det c, act_eps c⟩

end BlockLevi

open BlockLevi

universe u

/-- The GL blocks and remaining rational orthogonal space give the two Levi products. -/
theorem blockLevi : BlockLeviStatement.{u} := by
  intro F _ _ m d s hs
  obtain ⟨hm,hl⟩ := identify standardFlagStatement s hs (pairNormalizerStatement.{u,0} F m d).1
  exact products s hm hl

end Langlands.Endoscopy.EvenOrthogonal
