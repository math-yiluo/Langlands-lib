import Langlands.Endoscopy.Classical.TitsEvenGeometry

/-! # Realization, exhaustion and transport in type D -/

noncomputable section
namespace Langlands.Endoscopy.ClassicalTits.Even

open EvenOrthogonal (Cuts StandardFlag)
open EvenOrthogonal.MatrixModel hiding Coord turn
open SelfDualBlocks
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints _root_.Matrix

universe u v
namespace Geometry

attribute [local implicit_reducible] Kind.dim SplitBC.size

variable {m n : ℕ} {K : Type v} [Field K] [CharZero K]

def raw (c : Cuts n) : Lattice n := fun i => -SplitBC.cutLabel .sp c (SplitBC.row .sp i)

theorem raw_exp (c : Cuts n) (j : I n) : exponent .even (raw c) j = -SplitBC.cutLabel .sp c j := by
  rcases halves j with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact exponent_left _ _ _
  · rw [exponent_rev_left .even (by decide), SplitBC.cutLabel_isSelfDual]; rfl

theorem raw_nonneg (c : Cuts n) (i : Fin n) : 0 ≤ raw c i :=
  neg_nonneg.mpr (le_of_not_gt fun h => i.isLt.not_ge (SplitBC.le_of_cutLabel_pos h))

theorem raw_zero (c : Cuts n) (i : Fin n) : raw c i = 0 ↔ c.last ≤ i.val := by
  constructor
  · intro h
    by_contra! hl
    exact (neg_pos.mpr (cutLabel_neg_of_lt_last (c := c) (x := SplitBC.row .sp i) hl)).ne' h
  · intro h
    apply le_antisymm _ (raw_nonneg c i)
    exact neg_nonpos.mpr (le_of_not_gt fun h' => h.not_gt (SplitBC.lt_last_of_cutLabel_neg h'))

theorem centralizer (c : Cuts n) (M : MatGL n K) :
    IsBlockDiagonal (SplitBC.cutLabel .sp c) M.val ↔ Commute (diag K (raw c) (two K)) M := by
  rw [Commute, SemiconjBy, Units.ext_iff, Units.val_mul, Units.val_mul, diag_val, torus]
  constructor
  · intro h
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, raw_exp, raw_exp]
    by_cases e : SplitBC.cutLabel .sp c i = SplitBC.cutLabel .sp c j
    · rw [e, mul_comm]
    · rw [h i j e, mul_zero, zero_mul]
  · intro h i j hij
    have e := congrArg (fun A : Square .even n K => A i j) h
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, raw_exp, two, Units.val_mk0] at e
    by_contra he
    rw [mul_comm (M.val i j)] at e
    exact hij (neg_injective (two_inj (K := K) (mul_right_cancel₀ he e)))

theorem wing_comm (c : Cuts m) (r : K) (hr : r ≠ 0) :
    Commute (diag K (raw c.widen) (two K)) (wingBasis m r hr) := by
  apply (centralizer _ _).mp
  intro i j hij
  by_contra hn
  apply hij
  have hz (i : EvenOrthogonal.MatrixModel.Coord m) (hi : i.val = m ∨ i.val = m + 1) :
      SplitBC.cutLabel .sp c.widen i = 0 := by
    rcases hi with h | h
    · rw [show i = mid m from Fin.ext h, cutLabel_widen_mid]
    · rw [show i = mid' m from Fin.ext h, cutLabel_widen_mid']
  rcases isMiddleBlock_wingBasis r hr i j hn with h | ⟨hi,hj⟩
  · rw [Fin.ext h]
  · rw [hz i hi, hz j hj]

theorem comm_iff {G : Type*} [Group G] {x y z w g : G}
    (h : g * x = y * g) (k : g * z = w * g) : Commute x z ↔ Commute y w := by
  have e : g * (x * z) = y * w * g := by rw [← mul_assoc, h, mul_assoc, k, mul_assoc]
  have f : g * (z * x) = w * y * g := by rw [← mul_assoc, k, mul_assoc, h, mul_assoc]
  rw [Commute, SemiconjBy, Commute, SemiconjBy, ← mul_right_inj g, e, f, mul_left_inj]

section Levels
variable {F : Type u} [Field F] [CharZero F] [Algebra F K] {d : Fˣ} {r : K}

omit [CharZero K] [CharZero F] in
theorem level_of_turn (s : StandardFlag m d) (h : Turned s r) :
    (level s r).level = (swapLast _).act (raw (cells s)) := by
  ext i
  simp [level, Signed.act, swapLast, raw, h]

omit [CharZero K] [CharZero F] in
theorem level_of_not (s : StandardFlag m d) (h : ¬Turned s r) :
    (level s r).level = raw (cells s) := by
  ext i
  simp [level, raw, h]

theorem level_basis (hr : r ^ 2 = algebraMap F K d.val) (s : StandardFlag m d) :
    let P := (splitting m d r hr)⁻¹ * bc K (basis s)
    P * diag K (raw (cells s)) (two K) = diag K (level s r).level (two K) * P := by
  dsimp only
  rcases s with ⟨c, _ | w⟩
  · rw [level_of_not _ (by simp [Turned])]
    simp only [basis, cells, map_one, mul_one]
    exact (wing_comm c r (root_ne_zero hr)).inv_right.symm.eq
  · have ew : (algebraMap F K w.1) ^ 2 = r ^ 2 := by rw [← map_pow, w.2, hr]
    have hb : basis (⟨c, some w⟩ : StandardFlag m d) = wingBasis m w.val (wing_ne_zero w) := rfl
    rw [hb, bc_wing]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ ew with e | e
    · have h : ¬Turned (⟨c, some w⟩ : StandardFlag m d) r := by
        simp [Turned, e, CharZero.eq_neg_self_iff, root_ne_zero hr]
      rw [level_of_not _ h]
      have hB : wingBasis m (algebraMap F K w.1) ((map_ne_zero_iff _
          (algebraMap F K).injective).mpr (wing_ne_zero w)) = splitting m d r hr := by
        unfold splitting; congr 1
      rw [hB, inv_mul_cancel, one_mul, mul_one]
    · have h : Turned (⟨c, some w⟩ : StandardFlag m d) r := ⟨w, rfl, e⟩
      have hB : wingBasis m (algebraMap F K w.1) ((map_ne_zero_iff _
          (algebraMap F K).injective).mpr (wing_ne_zero w)) = splitting m d r hr * swapMatrix m := by
        unfold splitting
        rw [← wing_neg]
        congr 1
      rw [level_of_turn _ h, hB, inv_mul_cancel_left]
      exact swap_diag _ _

end Levels

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {d : F.Carrierˣ}
  [Algebra F.Carrier K] {r : K}

attribute [local instance] SplitBC.padic_charZero

theorem mem_level (hr : r ^ 2 = algebraMap F.Carrier K d.val) (s : StandardFlag m d)
    (g : points m d) : g ∈ (standardParabolic F s).M ↔
      Commute (diag K (level s r).level (two K)) (readGL hr g.val) := by
  change g.val ∈ Aubert.General.conjugateSubgroup (basis s)
    ((shape (SplitBC.cutLabel .sp (cells s))).leviSubgroup F.Carrier) ↔ _
  rw [Aubert.General.mem_conjugateSubgroup, mem_leviSubgroup_iff _ (SplitBC.cutLabel_monotone _),
    centralizer, Commute, SemiconjBy, ← (bc_inj (K := K)).eq_iff, map_mul, map_mul _ _ (diag F.Carrier _ _), bc_diag, map_two]
  apply comm_iff (level_basis hr s)
  rw [map_mul, map_mul, map_inv, readGL]
  group

omit [CharZero K] in
theorem no_wing (s : StandardFlag m d) (h : ¬IsSquare d.val) : s.wing = none := by
  cases e : s.wing with
  | none => rfl
  | some w => exact (h (isSquare_iff_exists_sq _ |>.mpr ⟨w.1, w.2.symm⟩)).elim

theorem swap_fix (x : Lattice (m + 1)) : (swapLast _).act x = x ↔ x (Fin.last m) = 0 := by
  constructor
  · intro h
    have e := congrFun h (Fin.last m)
    simpa [swapLast, Signed.act, CharZero.neg_eq_self_iff] using e
  · intro h
    ext i
    by_cases e : i.val = m
    · rw [(last_iff _).mp e]; simp [swapLast, Signed.act, h]
    · simp [swapLast, Signed.act, e]

theorem swap_positive : (positive .even (m + 1)).image (swapLast _).act = positive .even (m + 1) := by
  refine Finset.eq_of_subset_of_card_le ?_ (Finset.card_image_of_injective _
    (Coroot.act_injective _)).ge
  intro q hq
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
  rw [Coroot.positive_iff] at hx ⊢
  rcases hx with ⟨i,j,h,rfl⟩ | ⟨_,i,j,h,rfl⟩ | ⟨e,_⟩ | ⟨e,_⟩ <;> try cases e
  all_goals
    have hi : i.val + 1 ≠ m + 1 := by omega
    have hd : ∃ u v, u < v ∧ axis u - axis v = axis i - axis j := ⟨i,j,h,rfl⟩
    have hs : ∃ u v, u < v ∧ axis u + axis v = axis i + axis j := ⟨i,j,h,rfl⟩
    simp only [map_sub, map_add, Coroot.act_axis, swapLast, Equiv.refl_apply, decide_eq_true_eq,
      hi, ↓reduceIte]
    split <;> try simp only [sub_neg_eq_add, ← sub_eq_add_neg]
    all_goals
      first | exact Or.inl hd | exact Or.inr (Or.inl ⟨by decide, hs⟩)

omit [CharZero K] in
theorem level_standard (s : StandardFlag m d) (r : K) : (level s r).Standard := by
  classical
  constructor
  · intro q hq
    rcases Coroot.positive_iff.mp hq with ⟨i,j,h,rfl⟩ | ⟨_,i,j,h,rfl⟩ | ⟨e,_⟩ | ⟨e,_⟩ <;> try cases e
    all_goals
      have hi : i.val ≠ m := by omega
      have hi' : (level s r).level i = raw (cells s) i := by simp [level, hi, raw]
      have hj : (level s r).level j = raw (cells s) j ∨
          (level s r).level j = -raw (cells s) j := by
        simp only [level, raw]; split <;> simp
      have hle : raw (cells s) j ≤ raw (cells s) i := neg_le_neg
        (SplitBC.cutLabel_monotone _ (show SplitBC.row .sp i ≤ SplitBC.row .sp j from h.le))
      have := raw_nonneg (cells s) j
      simp only [axis, sub_dotProduct, add_dotProduct, single_dotProduct, one_mul, hi']
      omega
  · by_cases hs : IsSquare d.val
    · have e : (level s r).galois = Signed.identity _ := by simp [level, hs]
      rw [e]
      exact ⟨(Finset.image_congr (g := id) (fun x _ => Signed.act_identity x)).trans Finset.image_id,
        Signed.act_identity _⟩
    · have e : (level s r).galois = swapLast _ := by simp [level, hs]
      rw [e, swap_fix]
      refine ⟨swap_positive, ?_⟩
      simp [level, cells, no_wing F s hs, show SplitBC.row .sp (Fin.last m) = mid m from rfl,
        cutLabel_widen_mid]

/-- The zero and sum tests imposed by the two shapes of type D coroots. -/
def Tests (y x : Lattice n) : Prop :=
  (∀ i j, y i = y j → x i = x j) ∧ (∀ i j, i ≠ j → y i + y j = 0 → x i + x j = 0)

theorem tests_iff (L : Levi .even n) (x : Lattice n) :
    (∀ q ∈ L.pos, dotProduct q x = 0) ↔ Tests L.level x := by
  constructor
  · intro h
    have hd (i j : Fin n) (hij : i < j) (he : L.level i = L.level j) : x i = x j := by
      have hq := h (axis i - axis j) (Finset.mem_filter.mpr ⟨Coroot.positive_iff.mpr
        (Or.inl ⟨i,j,hij,rfl⟩), by simp [axis, sub_dotProduct, he]⟩)
      simpa [axis, sub_dotProduct, sub_eq_zero] using hq
    have hs (i j : Fin n) (hij : i < j) (he : L.level i + L.level j = 0) : x i + x j = 0 := by
      have hq := h (axis i + axis j) (Finset.mem_filter.mpr ⟨Coroot.positive_iff.mpr
        (Or.inr (Or.inl ⟨by decide,i,j,hij,rfl⟩)), by simpa [axis, add_dotProduct] using he⟩)
      simpa [axis, add_dotProduct] using hq
    constructor
    · intro i j e
      rcases lt_trichotomy i j with a | rfl | a
      · exact hd i j a e
      · rfl
      · exact (hd j i a e.symm).symm
    · intro i j ne e
      rcases lt_or_gt_of_ne ne with a | a
      · exact hs i j a e
      · rw [add_comm]; exact hs j i a ((add_comm _ _).trans e)
  · intro h q hq
    obtain ⟨hp,he⟩ := Finset.mem_filter.mp hq
    rcases Coroot.positive_iff.mp hp with ⟨i,j,hij,rfl⟩ | ⟨_,i,j,hij,rfl⟩ | ⟨e,_⟩ | ⟨e,_⟩ <;> try cases e
    · simp only [axis, sub_dotProduct, single_dotProduct, one_mul, sub_eq_zero] at he ⊢
      exact h.1 _ _ he
    · simp only [axis, add_dotProduct, single_dotProduct, one_mul] at he ⊢
      exact h.2 _ _ hij.ne he

theorem read_entry (hr : r ^ 2 = algebraMap F.Carrier K d.val) (s : StandardFlag m d)
    {g : points m d} (hg : g ∈ (standardParabolic F s).M) (i j : I (m + 1))
    (hn : (frame m d r hr).read g i j ≠ 0) :
    exponent .even (level s r).level i = exponent .even (level s r).level j := by
  have e := congrArg (fun z : MatGL (m + 1) K => z.val i j) ((mem_level F hr s g).mp hg).eq
  simp only [Units.val_mul, diag_val, torus, Matrix.diagonal_mul, Matrix.mul_diagonal, two,
    Units.val_mk0] at e
  rw [mul_comm ((readGL hr g.val).val i j)] at e
  exact two_inj (K := K) (mul_right_cancel₀ hn e)

theorem mem_iff (hr : r ^ 2 = algebraMap F.Carrier K d.val) (s : StandardFlag m d)
    (g : points m d) : g ∈ (standardParabolic F s).M ↔
    IsBlockDiagonal (exponent .even (level s r).level) ((frame m d r hr).read g) := by
  constructor
  · intro hg i j ne
    by_contra hn
    exact ne (read_entry F hr s hg i j hn)
  · intro h
    apply (mem_level F hr s g).mpr
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, diag_val, torus]
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases e : exponent .even (level s r).level i = exponent .even (level s r).level j
    · rw [e, mul_comm]
    · have hz : (readGL hr g.val).val i j = 0 := h i j e
      rw [hz, zero_mul, mul_zero]

theorem read_form (hr : r ^ 2 = algebraMap F.Carrier K d.val) (g : points m d) :
    let X : Matrix (EvenOrthogonal.MatrixModel.Coord m) (EvenOrthogonal.MatrixModel.Coord m) K :=
      (frame m d r hr).read g
    Xᵀ * (splitGram m : GeneralLinear _ K).val * X = (splitGram m : GeneralLinear _ K).val := by
  have h : bc K g.val ∈ points m (unitMap K d) := by
    have hg := g.property
    rw [mem_points_iff, twist_eq_self_iff, MonoidHom.mem_ker] at hg ⊢
    constructor
    · rw [← bc_gram]
      have e := congrArg (algebraMap F.Carrier K).mapMatrix hg.1
      rw [map_mul, map_mul] at e
      exact e
    · change Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map _ g.val) = 1
      rw [Matrix.GeneralLinearGroup.map_det]
      exact (congrArg (unitMap K) hg.2).trans (map_one _)
  have e : bc K g.val = splitting m d r hr * readGL hr g.val * (splitting m d r hr)⁻¹ := by
    unfold readGL; group
  rw [e, conj_mem_points_iff, splitting, wingBasis_twist_form (d := unitMap K d)
    (root_ne_zero hr) hr, twist_eq_self_iff] at h
  exact h.1

theorem wing_same (c : Cuts m) (hc : c.last = m) (w : {w : F.Carrier // w ^ 2 = d.val}) :
    (standardParabolic F (⟨c, some w⟩ : StandardFlag m d)).M =
    (standardParabolic F (⟨c, none⟩ : StandardFlag m d)).M := by
  let s : StandardFlag m d := ⟨c,some w⟩
  have eq := ((EvenOrthogonal.standardFlagStatement F.Carrier m d s).2.2.2.2.2.2.2 hc).2
  obtain ⟨_,_,he⟩ := comparisonStatement F m d
  change (standardParabolic F s).M = (standardParabolic F s.eraseWing).M
  rw [(he s).2, (he s.eraseWing).2, eq]

omit [CharZero K] in
theorem zero_test (r : K) (s : StandardFlag m d)
    (x : Lattice (m + 1)) (hx : x ∈ (level s r).splitCenter) {g : points m d}
    (hg : g ∈ (standardParabolic F s).M) (i : Fin (m + 1)) (hi : (level s r).level i = 0)
    (he : ∀ t : StandardFlag m d, g ∈ (standardParabolic F t).M → (level t r).level i = 0) :
    x i = 0 := by
  have ht := (tests_iff _ _).mp hx.2
  have hzero (j : Fin (m + 1)) (hj : (level s r).level j = 0) (ne : i ≠ j) : x i = 0 := by
    have h1 := ht.1 i j (hi.trans hj.symm)
    have h2 := ht.2 i j ne (by omega)
    omega
  have hraw (t : StandardFlag m d) (e : (level t r).level i = 0) : (cells t).last ≤ i.val := by
    apply (raw_zero _ i).mp
    simp only [level] at e
    unfold raw
    split at e <;> simp_all only [one_mul, neg_one_mul, neg_eq_zero]
  have hle := hraw s hi
  rcases s with ⟨c, _ | w⟩
  · let s : StandardFlag m d := ⟨c, none⟩
    have ez (j : Fin (m + 1)) (h : c.last ≤ j.val) : (level s r).level j = 0 := by
      rw [level_of_not _ (by simp [s, Turned])]
      exact (raw_zero _ _).mpr h
    have hlast := ez (Fin.last m) (SplitBC.last_le c)
    by_cases e : i = Fin.last m
    · subst i
      by_cases hs : IsSquare d.val
      · by_cases hc : c.last = m
        · obtain ⟨z,hz⟩ := hs.exists_sq
          let w : {w : F.Carrier // w ^ 2 = d.val} := ⟨z,hz.symm⟩
          have hm := hraw ⟨c, some w⟩ (he _ (by rw [wing_same F c hc w]; exact hg))
          change c.finish.last ≤ m at hm
          rw [Cuts.last_finish] at hm
          omega
        · have hl := SplitBC.last_le c
          exact hzero ⟨c.last, by omega⟩ (ez _ le_rfl) (fun e => hc (congrArg Fin.val e.symm))
      · apply (swap_fix x).mp
        have fx := hx.1
        simpa [level, hs] using fx
    · exact hzero _ hlast e
  · change c.finish.last ≤ i.val at hle
    rw [Cuts.last_finish] at hle
    omega

theorem central_diag (hr : r ^ 2 = algebraMap F.Carrier K d.val) (s : StandardFlag m d)
    (x : Lattice (m + 1)) (hx : x ∈ (level s r).splitCenter) {g : points m d}
    (hg : g ∈ (standardParabolic F s).M) (t : Kˣ) : Commute (diag K x t) (readGL hr g.val) := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, diag_val, torus]
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hz : (readGL hr g.val).val i j = 0
  · simp [hz]
  have he (q : StandardFlag m d) (hq : g ∈ (standardParabolic F q).M) :=
    read_entry F hr q hq i j hz
  have ht := (tests_iff _ _).mp hx.2
  have e : exponent .even x i = exponent .even x j := by
    have h := he s hg
    rcases halves i with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;> rcases halves j with ⟨j,rfl⟩ | ⟨j,rfl⟩ <;>
      simp only [exponent_left, exponent_rev_left .even (by decide)] at h he ⊢
    · exact ht.1 _ _ h
    · by_cases ne : i = j
      · subst j
        have h0 := zero_test F r s x hx hg i (by omega) (fun q hq => by have := he q hq; omega)
        omega
      · have := ht.2 i j ne (by omega); omega
    · by_cases ne : i = j
      · subst j
        have h0 := zero_test F r s x hx hg i (by omega) (fun q hq => by have := he q hq; omega)
        omega
      · have := ht.2 i j ne (by omega); omega
    · exact congrArg Neg.neg (ht.1 _ _ (neg_injective h))
  rw [e, mul_comm]

omit [CharZero K] in
theorem diag_mul (x : Lattice n) (t u : Kˣ) : diag K x (t * u) = diag K x t * diag K x u := by
  apply Units.ext
  rw [Units.val_mul, diag_val, diag_val, diag_val, torus, torus, torus, Matrix.diagonal_mul_diagonal]
  simp [mul_zpow]

theorem realizes (hr : r ^ 2 = algebraMap F.Carrier K d.val) (s : StandardFlag m d) :
    (frame m d r hr).Realizes (level s r) (standardParabolic F s) F.Carrier := by
  have hf := faithful (m := m) hr
  refine ⟨hf, level_standard F s r, ?_⟩
  rintro ⟨x,hx⟩
  have hgal (hs : ¬IsSquare d.val) : (swapLast _).act x = x := by
    simpa [level, hs] using hx.1
  choose f h using diag_point hr x hgal
  have he (t : F.Carrierˣ) : readGL hr (f t).val = diag K x (unitMap K t) := by
    apply Units.ext
    rw [diag_val]; exact h t
  have hm (t) : f t ∈ (standardParabolic F s).M := by
    rw [mem_level F hr, he]
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, diag_val, diag_val]
    exact (Matrix.commute_diagonal _ _).eq
  let c : F.Carrierˣ →* (standardParabolic F s).M :=
    { toFun t := ⟨f t, hm t⟩
      map_one' := by
        apply Subtype.ext
        apply hf.1
        change (frame m d r hr).read (f 1) = (frame m d r hr).read 1
        rw [h, map_one, hf.2.1]
        simp [torus]
      map_mul' := by
        intro a b
        apply Subtype.ext
        apply hf.1
        change (frame m d r hr).read (f (a * b)) = (frame m d r hr).read (f a * f b)
        rw [hf.2.2, h, h, h, map_mul, ← diag_val, diag_mul, Units.val_mul, diag_val, diag_val] }
  have hc (t) (z : (standardParabolic F s).M) : Commute (c t) z := by
    apply Subtype.ext
    apply hf.1
    change (frame m d r hr).read (f t * z.val) = (frame m d r hr).read (z.val * f t)
    rw [hf.2.2, hf.2.2, h, ← diag_val]
    exact congrArg Units.val (central_diag F hr s x hx z.property (unitMap K t)).eq
  exact ⟨c, fun t => h t, fun t => ⟨Subgroup.mem_top _, fun z _ => hc t z⟩,
    Subgroup.mem_center_iff.mpr (fun z => (hc (-1) z).eq.symm)⟩

/-- Even signed permutations in the level stabilizer recover the two coroot tests.
When an index cannot move, its level is zero, and two vanishing levels permit
simultaneous sign change instead of interchange. -/
theorem tests_of_fixed (P : Prop) (y x : Lattice (m + 1)) (hy : P → y (Fin.last m) = 0)
    (h : ∀ a : Signed (m + 1), Even a.flips.card →
      (P → a.perm (Fin.last m) = Fin.last m) → a.act y = y → a.act x = x) : Tests y x := by
  have aux (i j : Fin (m + 1)) (ne : i ≠ j) (b : Bool)
      (he : y i = if b then -y j else y j) : x i = if b then -x j else x j := by
    have parity (e : Equiv.Perm (Fin (m + 1))) (c : Bool) :
        Even (Signed.flips ⟨e, fun k => if k = i ∨ k = j then c else false⟩).card := by
      cases c
      · simp [Signed.flips]
      · have ef : (Signed.flips ⟨e, fun k => if k = i ∨ k = j then true else false⟩) =
            {i, j} := by ext k; simp [Signed.flips]
        rw [ef, Finset.card_pair ne]
        exact even_two
    by_cases hi : y i = 0
    · have hj : y j = 0 := by
        cases b
        · exact he.symm.trans hi
        · have : y i = -y j := he
          omega
      have e := h ⟨Equiv.refl _, fun k => if k = i ∨ k = j then true else false⟩
        (parity _ true) (fun _ => rfl) (by
          ext k
          by_cases ki : k = i
          · subst k; simp [Signed.act, hi]
          by_cases kj : k = j
          · subst k; simp [Signed.act, hj]
          simp [Signed.act, ki, kj])
      have ei := congrFun e i
      have ej := congrFun e j
      simp [Signed.act, CharZero.neg_eq_self_iff] at ei ej
      simp [ei, ej]
    have hj : y j ≠ 0 := fun e => hi (by simp [e] at he; exact he)
    have e := h ⟨Equiv.swap i j, fun k => if k = i ∨ k = j then b else false⟩ (parity _ b)
      (fun hp => Equiv.swap_apply_of_ne_of_ne
        (fun ei => hi (ei ▸ hy hp)) (fun ej => hj (ej ▸ hy hp))) (by
        ext k
        by_cases ki : k = i
        · subst k; simp [Signed.act, he]
        by_cases kj : k = j
        · subst k; cases b <;> simp [Signed.act, he]
        simp [Signed.act, ki, kj, Equiv.swap_apply_of_ne_of_ne ki kj])
    simpa [Signed.act] using (congrFun e i).symm
  constructor
  · intro i j e
    by_cases ne : i = j
    · rw [ne]
    exact aux i j ne false e
  · intro i j ne e
    have ep : x i = -x j := aux i j ne true (show y i = -y j by omega)
    omega

theorem lift_diag (a : Signed n) (x : Lattice n) (t : Kˣ) :
    liftGL K a * diag K x t = diag K (a.act x) t * liftGL K a :=
  mono_diag a x t (BC.Transporter.scalar K .even a)

theorem exhausts (hr : r ^ 2 = algebraMap F.Carrier K d.val) (s : StandardFlag m d) :
    (frame m d r hr).Exhausts (level s r) (standardParabolic F s) F.Carrier := by
  rintro x ⟨f,hf⟩
  let y := f (two F.Carrier)
  have ey : readGL hr y.val.val = diag K x (two K) := by
    apply Units.ext
    rw [diag_val, ← map_two (F := F.Carrier)]
    exact hf.1 _
  constructor
  · by_cases hs : IsSquare d.val
    · simpa only [level, ite_eq_left hs] using Signed.act_identity x
    have h := must_commute hr hs (diag F.Carrier x (two F.Carrier)) y.val.val
      (by rw [bc_diag, map_two, ey])
    rw [bc_diag, map_two] at h
    simp only [level, ite_eq_right hs]
    apply diag_inj (K := K)
    exact mul_right_cancel ((swap_diag x (two K)).symm.trans h.eq)
  · apply (tests_iff _ _).mpr
    have hz (hs : ¬IsSquare d.val) : (level s r).level (Fin.last m) = 0 := by
      apply (swap_fix _).mp
      simpa only [level, ite_eq_right hs] using (level_standard F s r).2.2
    apply tests_of_fixed (¬IsSquare d.val) _ _ hz
    intro a he ha hfix
    obtain ⟨g,hg⟩ := matrix_point hr a he ha
    have eg : readGL hr g.val = liftGL K a := Units.ext (hg.trans (lift_val K a).symm)
    have gm : g ∈ (standardParabolic F s).M := by
      rw [mem_level F hr, eg]
      exact ((lift_diag a (level s r).level (two K)).trans (by rw [hfix])).symm
    have hc : Commute y.val g :=
      congrArg Subtype.val ((hf.2.1 _).2 ⟨g,gm⟩ (Subgroup.mem_top _)).eq
    have ec : Commute (readGL hr y.val.val) (readGL hr g.val) := by
      apply Units.ext
      have hm := (faithful (m := m) hr).2.2
      rw [Units.val_mul, Units.val_mul]
      change (frame m d r hr).read y.val * (frame m d r hr).read g =
        (frame m d r hr).read g * (frame m d r hr).read y.val
      rw [← hm, ← hm, hc.eq]
    rw [ey, eg] at ec
    apply diag_inj (K := K)
    exact mul_right_cancel ((lift_diag a x (two K)).symm.trans ec.eq.symm)

/-- Each level, transported to the other side, is split central there. -/
theorem relative_levels {L M : Levi .even n} {a : Signed n} (hl : L.Standard)
    (hm : M.Standard) (ha : L.Relative M a) :
    a.inverse.act M.level ∈ L.splitCenter ∧ a.act L.level ∈ M.splitCenter := by
  constructor
  · constructor
    · apply Coroot.act_injective a
      rw [ha.2.1, Signed.act_inverse_act, hm.2.2]
    · intro q hq
      rw [← a.dotProduct_act, Signed.act_inverse_act]
      exact (Finset.mem_filter.mp (ha.act_mem_pos_iff.mpr hq)).2
  · constructor
    · rw [← ha.2.1, hl.2.2]
    · intro q hq
      rw [← ha.2.2] at hq
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hq
      rw [Signed.dotProduct_act]
      exact (Finset.mem_filter.mp hw).2

omit [CharZero K] in
theorem fixes_last {s t : StandardFlag m d} {a : Signed (m + 1)}
    (ha : (level s r).Relative (level t r) a) (hs : ¬IsSquare d.val) :
    a.perm (Fin.last m) = Fin.last m := by
  by_contra he
  have ne : (a.perm (Fin.last m)).val ≠ m := fun e => he ((last_iff _).mp e)
  have h := congrFun (ha.2.1 (fun _ => 1)) (a.perm (Fin.last m))
  cases e : a.flip (Fin.last m) <;> simp [level, hs, swapLast, Signed.act, e, ne] at h

theorem carries (hr : r ^ 2 = algebraMap F.Carrier K d.val) {s t : StandardFlag m d}
    {a : Signed (m + 1)} (ha : (level s r).Relative (level t r) a)
    {g : points m d} (hg : (frame m d r hr).read g = matrix .even K a) :
    Frame.Carries (standardParabolic F s) (standardParabolic F t) g := by
  intro z
  have eg : readGL hr g.val = liftGL K a := Units.ext (hg.trans (lift_val K a).symm)
  have hz : liftGL K a * readGL hr z.val = readGL hr (g * z * g⁻¹).val * liftGL K a := by
    rw [← eg]
    apply Units.ext
    have hm := (faithful (m := m) hr).2.2
    rw [Units.val_mul, Units.val_mul]
    change (frame m d r hr).read g * (frame m d r hr).read z =
      (frame m d r hr).read (g * z * g⁻¹) * (frame m d r hr).read g
    rw [← hm, ← hm, inv_mul_cancel_right]
  have hconj (x : Lattice (m + 1)) := comm_iff (lift_diag a x (two K)) hz
  obtain ⟨hx,hy⟩ := relative_levels (level_standard F s r) (level_standard F t r) ha
  constructor
  · intro h
    have e := (hconj _).mp (central_diag F hr s _ hx h (two K))
    rw [Signed.act_inverse_act] at e
    exact (mem_level F hr t _).mpr e
  · intro h
    exact (mem_level F hr s _).mpr ((hconj _).mpr (central_diag F hr t _ hy h (two K)))

theorem transport (hr : r ^ 2 = algebraMap F.Carrier K d.val) (s t : StandardFlag m d) :
    (frame m d r hr).Transport (level s r) (level t r) (standardParabolic F s)
      (standardParabolic F t) := by
  intro a he ha
  have hp := he rfl rfl
  obtain ⟨g,hg⟩ := matrix_point hr a hp (fixes_last F ha)
  have h := carries F hr ha hg
  have hc : (frame m d r hr).connected = ⊤ := rfl
  refine ⟨g,hg,?_,?_,?_⟩
  · intro z
    rw [hc, inf_top_eq, inf_top_eq]
    exact h z
  · refine iff_of_true (Subgroup.mem_top _) ?_
    rintro ⟨_,ho⟩
    rw [Nat.even_iff.mp hp] at ho
    contradiction
  · exact iff_of_true h ⟨ha, rfl, by simp [level]⟩

end Geometry

/-- The pinned rational matrices and the split central cocharacters of standard
Levis of the quasi-split even special orthogonal group. -/
theorem geometry : GeometryStatement.{u,v} := by
  intro p _ F m d K _ _ _ r hr s
  exact ⟨Geometry.realizes F hr s, Geometry.exhausts F hr s, fun t => Geometry.transport F hr s t⟩

end Langlands.Endoscopy.ClassicalTits.Even
