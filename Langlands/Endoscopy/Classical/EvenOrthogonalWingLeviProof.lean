import Langlands.Endoscopy.Classical.EvenOrthogonalParabolicStatement
import Langlands.Endoscopy.Classical.EvenOrthogonalGeometry
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp

/-! # Levi subgroups with a split wing -/

noncomputable section
namespace Langlands.Endoscopy.EvenOrthogonal

open Module EpsilonHermitianForm
open scoped _root_.Matrix

namespace Wing

variable {m : ℕ} {F : Type*} [Field F] {d : Fˣ} (c : Cuts m)

/-- A position specified by its endpoint and its zero-based offset in that block. -/
abbrev I := Σ b : c.finish.ends, Fin (c.finish.width b)
abbrev J := I c ⊕ I c

def pos (i : I c) : ℕ := c.finish.start i.1 + i.2.val

variable {c}

theorem pos_lt (i : I c) : pos c i < i.1.val := by
  have h := i.2.isLt
  unfold Cuts.width at h
  unfold pos
  omega

theorem pos_le (i : I c) : pos c i ≤ m := by
  have := (c.finish.bounds _ i.1.property).2
  have := pos_lt i
  omega

/-- The prefix ending at a cut consists of precisely the blocks up to that cut. -/
theorem pos_lt_iff (i : I c) (b : c.finish.ends) : pos c i < b.val ↔ i.1 ≤ b := by
  refine ⟨fun h => ?_, fun h => lt_of_lt_of_le (pos_lt i) h⟩
  by_contra! h'
  have hb : b.val ≤ c.finish.start i.1 := Finset.le_sup (f := id)
    (Finset.mem_filter.mpr ⟨b.property, h'⟩)
  unfold pos at h
  omega

theorem pos_inj (c : Cuts m) : Function.Injective (pos c) := by
  intro i j h
  have e : i.1 = j.1 := le_antisymm ((pos_lt_iff i j.1).mp (h ▸ pos_lt j))
    ((pos_lt_iff j i.1).mp (h ▸ pos_lt i))
  rcases i with ⟨b,i⟩
  rcases j with ⟨b',j⟩
  change b = b' at e
  subst b'
  exact congrArg (Sigma.mk b) (Fin.ext (Nat.add_left_cancel h))

theorem pos_surj (c : Cuts m) (k : ℕ) (hk : k ≤ m) : ∃ i : I c, pos c i = k := by
  let s := c.finish.ends.filter (k < ·)
  have hs : s.Nonempty := ⟨m+1, Finset.mem_filter.mpr
    ⟨Finset.mem_insert_self _ _, Nat.lt_succ_of_le hk⟩⟩
  obtain ⟨hb, hkb⟩ := Finset.mem_filter.mp (s.min'_mem hs)
  let b : c.finish.ends := ⟨s.min' hs, hb⟩
  have h : c.finish.start b ≤ k := by
    apply Finset.sup_le
    intro l hl
    obtain ⟨hl, hlb⟩ := Finset.mem_filter.mp hl
    exact le_of_not_gt (fun e => (not_le_of_gt hlb) (s.min'_le _ (Finset.mem_filter.mpr ⟨hl,e⟩)))
  change k < b.val at hkb
  exact ⟨⟨b, k - c.finish.start b, by unfold Cuts.width; omega⟩, Nat.add_sub_of_le h⟩

theorem card_I (c : Cuts m) : Fintype.card (I c) = m + 1 := by
  let f : I c → Fin (m + 1) := fun i => ⟨pos c i, Nat.lt_succ_of_le (pos_le i)⟩
  refine (Fintype.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)).trans (Fintype.card_fin _)
  · exact fun _ _ e => pos_inj c (congrArg Fin.val e)
  · intro k
    obtain ⟨i, hi⟩ := pos_surj c k.val (Nat.le_of_lt_succ k.isLt)
    exact ⟨i, Fin.ext hi⟩

variable (c) (r : {r : F // r ^ 2 = d.val})

def axis : J c → Space m F := Sum.elim (fun i => Cuts.leftAxis m r.val (pos c i))
  (fun i => Cuts.rightAxis m r.val (pos c i))

theorem root_ne : r.val ≠ 0 := fun h => d.ne_zero (by rw [← r.property, h, zero_pow (by decide)])

variable [CharZero F]

theorem dual (i j : J c) : form m d (axis c r i) (axis c r j.swap) = if i = j then 1 else 0 := by
  have hr := root_ne r
  have pair (i j : I c) : (pos c i = pos c j) ↔ i = j := (pos_inj c).eq_iff
  rcases i with i | i <;> rcases j with j | j <;>
    change pairing m d _ _ = _ <;>
    simp only [axis, Sum.swap_inl, Sum.swap_inr, Sum.elim_inl, Sum.elim_inr,
      Cuts.leftAxis, Cuts.rightAxis, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      ite_false] <;> split_ifs with hi hj <;>
    simp [pairing, Pi.single_apply, ← r.property] <;> (try simp [pair, eq_comm]) <;>
    first | (field_simp; ring1) | (have := pos_le i; have := pos_le j; grind)

theorem independent : LinearIndependent F (axis c r) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg j
  have h := congrArg (fun x => form m d x (axis c r j.swap)) hg
  simp only [map_sum_left, map_smul_left, dual, map_zero_left] at h
  simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h

/-- Paired axes indexed by two copies of the completed system of blocks. -/
def basis : Basis (J c) F (Space m F) :=
  basisOfLinearIndependentOfCardEqFinrank' _ (independent c r) (by
    simp only [J, Space, Index, Half, finrank_fintype_fun_eq_card, Fintype.card_sum,
      card_I, Fintype.card_option, Fintype.card_fin])

theorem basis_eq (i : J c) : basis c r i = axis c r i := by
  simp [basis]

theorem coord (x : Space m F) (j : J c) :
    (basis c r).repr x j = form m d x (basis c r j.swap) := by
  conv_rhs => lhs; rw [← (basis c r).sum_repr x]
  simp only [map_sum_left, map_smul_left, basis_eq, dual, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-! ## The adjoint in the split basis -/

abbrev mat (f : Module.End F (Space m F)) : Matrix (J c) (J c) F :=
  LinearMap.toMatrix (basis c r) (basis c r) f

omit [CharZero F] in
theorem symmetric (x y : Space m F) : form m d x y = form m d y x := by
  simpa [RingInvo.conj] using! (form m d).conj_swap y x

theorem adjoint (f g : Module.End F (Space m F)) :
    (∀ i j : J c, mat c r f i j = mat c r g j.swap i.swap) ↔
    ∀ x y, form m d (f x) y = form m d x (g y) := by
  simp only [mat, LinearMap.toMatrix_apply, coord, Sum.swap_swap]
  constructor
  · intro h x y
    have h' (i j : J c) : form m d (f (basis c r j)) (basis c r i) =
        form m d (basis c r j) (g (basis c r i)) := by
      rw [symmetric (basis c r j)]
      simpa only [Sum.swap_swap] using h i.swap j
    rw [← (basis c r).sum_repr x, ← (basis c r).sum_repr y]
    simp only [map_sum, map_smul, map_sum_left, map_smul_left, map_sum_right, map_smul_right, h']
  · intro h i j
    rw [h, symmetric]

def rep : full m d →* Matrix (J c) (J c) F where
  toFun g := mat c r g.val.toLinearMap
  map_one' := LinearMap.toMatrix_one _
  map_mul' g h := LinearMap.toMatrix_mul _ g.val.toLinearMap h.val.toLinearMap

theorem rep_inj : Function.Injective (rep c r) := by
  intro g h e
  have he : g.val.toLinearMap = h.val.toLinearMap :=
    (LinearMap.toMatrix (basis c r) (basis c r)).injective e
  exact Subtype.ext (LinearEquiv.ext fun x => LinearMap.congr_fun he x)

theorem rep_apply (g : full m d) (i j : J c) :
    rep c r g i j = (basis c r).repr (g.val (basis c r j)) i :=
  LinearMap.toMatrix_apply _ _ g.val.toLinearMap i j

/-- For an isometry the adjoint, computed by transposing and swapping both sides,
is the inverse. -/
theorem rep_dual (g : full m d) (i j : J c) :
    rep c r g i j = rep c r g⁻¹ j.swap i.swap := by
  apply (adjoint c r g.val.toLinearMap (g⁻¹).val.toLinearMap).mpr _ i j
  intro x y
  change form m d (g.val x) y = form m d x (g.val.symm y)
  exact (congrArg (form m d (g.val x)) (g.val.apply_symm_apply y).symm).trans
    (g.property x (g.val.symm y))

open _root_.Matrix

/-- Extend the action on the left half by the dual action. -/
def extend (A : GeneralLinearGroup (I c) F) : Matrix (J c) (J c) F :=
  fromBlocks A.val 0 0 (A⁻¹).valᵀ

omit [CharZero F] in
theorem extend_mul (A B : GeneralLinearGroup (I c) F) :
    extend c (A * B) = extend c A * extend c B := by
  simp [extend, fromBlocks_multiply, transpose_mul]

omit [CharZero F] in
theorem extend_one : extend c (1 : GeneralLinearGroup (I c) F) = 1 := by
  simp [extend]

omit [CharZero F] in
theorem extend_det (A : GeneralLinearGroup (I c) F) : (extend c A).det = 1 := by
  rw [extend, det_fromBlocks_zero₂₁, det_transpose, ← det_mul]
  simp

def act (A : GeneralLinearGroup (I c) F) : full m d :=
  ofLinearMap (form_nondegenerate m d) (toLin (basis c r) (basis c r) (extend c A)) (by
    let f := toLin (basis c r) (basis c r)
    have h : ∀ x y, form m d (f (extend c A) x) y = form m d x (f (extend c A⁻¹) y) := by
      apply (adjoint c r _ _).mp
      rintro (i|i) (j|j) <;> simp [mat, f, extend]
    intro x y
    rw [h, ← LinearMap.comp_apply]
    change form m d x (((toLin _ _ _).comp (toLin _ _ _)) y) = _
    rw [← toLin_mul, ← extend_mul, inv_mul_cancel, extend_one, toLin_one, LinearMap.id_apply])

theorem rep_act (A : GeneralLinearGroup (I c) F) : rep c r (act c r A) = extend c A :=
  LinearMap.toMatrix_toLin _ _ _

theorem act_special (A : GeneralLinearGroup (I c) F) : act c r A ∈ special m d := by
  apply Units.ext
  change (LinearEquiv.det (act c r A).val).val = 1
  rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix (basis c r)]
  exact (congrArg _root_.Matrix.det (rep_act c r A)).trans (extend_det c A)

/-! ## The two flags in these coordinates -/

abbrev flagWithWing : StandardFlag m d := ⟨c, some r⟩

def initial (f : I c → J c) (k : ℕ) : Submodule F (Space m F) :=
  Submodule.span F (basis c r '' (f '' {i | pos c i < k}))

theorem initial_common {k : ℕ} (hk : k ≤ m) :
    initial c r Sum.inl k = flag m F k ∧ initial c r Sum.inr k = oppositeFlag m F k := by
  constructor <;> unfold initial <;> first | unfold flag | unfold oppositeFlag
  all_goals
    congr 1
    ext v
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      change pos c i < k at hi
      refine ⟨⟨pos c i, hi.trans_le hk⟩, hi, ?_⟩
      simp [basis_eq, axis, Cuts.leftAxis, Cuts.rightAxis, hi.trans_le hk]
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨i, hi⟩ := pos_surj c j.val j.isLt.le
      exact ⟨_, ⟨i, by simpa only [Set.mem_ofPred_eq, hi] using hj, rfl⟩, by
        simp [basis_eq, axis, Cuts.leftAxis, Cuts.rightAxis, hi, j.isLt]⟩

theorem initial_last (f : I c → J c) (i : I c) (hi : pos c i = m) :
    initial c r f (m+1) = initial c r f m ⊔ Submodule.span F {basis c r (f i)} := by
  have h : {j : I c | pos c j < m+1} = {j | pos c j < m} ∪ {i} := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, ← (pos_inj c).eq_iff, hi]
    omega
  simp only [initial, h, Set.image_union, Set.image_singleton, Submodule.span_union]

theorem initial_completion : initial c r Sum.inl (m+1) = completion m r.val ∧
    initial c r Sum.inr (m+1) = oppositeCompletion m r.val := by
  obtain ⟨i, hi⟩ := pos_surj c m le_rfl
  have hr := root_ne r
  have left : (2 * r.val) • basis c r (.inl i) =
      Pi.single (.inl none) r.val + Pi.single (.inr none) 1 := by
    funext j
    rcases j with (_|j)|(_|j) <;> simp [basis_eq, axis, Cuts.leftAxis, hi] <;> field_simp
  have right : (-2 * r.val) • basis c r (.inr i) =
      Pi.single (.inl none) (-r.val) + Pi.single (.inr none) 1 := by
    funext j
    rcases j with (_|j)|(_|j) <;> simp [basis_eq, axis, Cuts.rightAxis, hi] <;> field_simp
  obtain ⟨hl,hr'⟩ := initial_common c r le_rfl
  rw [initial_last c r Sum.inl i hi, initial_last c r Sum.inr i hi, hl, hr',
    completion, oppositeCompletion, ← left, ← right, Submodule.span_singleton_smul_eq,
    Submodule.span_singleton_smul_eq] <;> simp [hr]

theorem spaces :
    (flagWithWing c r).spaces = Set.range (fun b : c.finish.ends => initial c r Sum.inl b.val) ∧
    (flagWithWing c r).oppositeSpaces =
      Set.range (fun b : c.finish.ends => initial c r Sum.inr b.val) := by
  have h (f : I c → J c) (U : ℕ → Submodule F (Space m F)) (V : Submodule F (Space m F))
      (hc : ∀ k ≤ m, initial c r f k = U k) (hv : initial c r f (m+1) = V) :
      (U '' (c.ends : Set ℕ)) ∪ {V} =
      Set.range (fun b : c.finish.ends => initial c r f b.val) := by
    ext W
    constructor
    · rintro (⟨k,hk,rfl⟩|rfl)
      · exact ⟨⟨k, Finset.mem_insert_of_mem hk⟩, hc k (c.bounds _ hk).2⟩
      · exact ⟨⟨m+1, Finset.mem_insert_self _ _⟩, hv⟩
    · rintro ⟨⟨k,hk⟩, rfl⟩
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact Or.inr hv
      · exact Or.inl ⟨k,hk,(hc k (c.bounds _ hk).2).symm⟩
  constructor
  · simpa [flagWithWing, StandardFlag.spaces] using
      h Sum.inl (flag m F) (completion m r.val) (fun _ hk => (initial_common c r hk).1)
        (initial_completion c r).1
  · simpa [flagWithWing, StandardFlag.oppositeSpaces] using
      h Sum.inr (oppositeFlag m F) (oppositeCompletion m r.val)
        (fun _ hk => (initial_common c r hk).2) (initial_completion c r).2

/-- Column support condition for preservation of one of the flags. -/
def Upper (g : full m d) (f : I c → J c) : Prop :=
  ∀ (i : J c) (j : I c), rep c r g i (f j) ≠ 0 → ∃ k : I c, k.1 ≤ j.1 ∧ f k = i

theorem upper_iff (g : full m d) (f : I c → J c) : Upper c r g f ↔
    ∀ b : c.finish.ends, g ∈ (form m d).siegelParabolic (initial c r f b.val) := by
  constructor
  · intro hg b
    apply mem_siegelParabolic_of_le
    change initial c r f b.val ≤ (initial c r f b.val).comap g.val.toLinearMap
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨j,hj,rfl⟩,rfl⟩
    change g.val (basis c r (f j)) ∈ initial c r f b.val
    apply (basis c r).mem_span_image.mpr
    intro i hi
    have h : rep c r g i (f j) ≠ 0 := by
      rw [rep_apply]; exact Finsupp.mem_support_iff.mp hi
    obtain ⟨k,hk,rfl⟩ := hg i j h
    exact ⟨k,(pos_lt_iff k b).mpr (hk.trans ((pos_lt_iff j b).mp hj)),rfl⟩
  · intro hg i j h
    have hj : basis c r (f j) ∈ initial c r f j.1.val :=
      Submodule.subset_span ⟨_, ⟨j, pos_lt j, rfl⟩, rfl⟩
    have hj' := apply_mem_of_mem_siegelParabolic (hg j.1) hj
    rw [rep_apply] at h
    obtain ⟨k,hk,rfl⟩ := (basis c r).mem_span_image.mp hj' (Finsupp.mem_support_iff.mpr h)
    exact ⟨k, (pos_lt_iff k j.1).mp hk, rfl⟩

theorem mem_iff (g : full m d) : g ∈ (flagWithWing c r).connectedM ↔
    (g ∈ special m d ∧ Upper c r g Sum.inl) ∧ Upper c r g Sum.inr := by
  simp only [StandardFlag.connectedM, StandardFlag.connectedP, Subgroup.mem_inf,
    Subgroup.mem_iInf, (spaces c r).1, (spaces c r).2, Set.forall_mem_range, upper_iff]

/-! ## Extracting and inserting the GL blocks -/

abbrev BlocksMat (F : Type*) := (b : c.finish.ends) →
  Matrix (Fin (c.finish.width b)) (Fin (c.finish.width b)) F

def pack : BlocksMat c F →+* Matrix (I c) (I c) F :=
  blockDiagonal'RingHom (fun b => Fin (c.finish.width b)) F

omit [CharZero F] in
theorem pack_inj : Function.Injective (pack c (F := F)) := blockDiagonal'_injective

omit [CharZero F] in
theorem pack_ne (a : BlocksMat c F) (i j : I c) (h : i.1 ≠ j.1) : pack c a i j = 0 :=
  blockDiagonal'_apply_ne a i.2 j.2 h

omit [CharZero F] in
theorem pack_eq (a : BlocksMat c F) (b : c.finish.ends) (i j : Fin (c.finish.width b)) :
    pack c a ⟨b,i⟩ ⟨b,j⟩ = a b i j := blockDiagonal'_apply_eq a b i j

def assembleGL : c.finish.Blocks F →* GeneralLinearGroup (I c) F where
  toFun a := {
    val := pack c (fun b => (a b).val)
    inv := pack c (fun b => ((a b)⁻¹).val)
    val_inv := by
      rw [← map_mul, show (fun b => (a b).val) * (fun b => ((a b)⁻¹).val) = (1 : BlocksMat c F)
        from funext fun b => (a b).val_inv, map_one]
    inv_val := by
      rw [← map_mul, show (fun b => ((a b)⁻¹).val) * (fun b => (a b).val) = (1 : BlocksMat c F)
        from funext fun b => (a b).inv_val, map_one] }
  map_one' := Units.ext (map_one (pack c))
  map_mul' a b := Units.ext (map_mul (pack c) (fun i => (a i).val) (fun i => (b i).val))

theorem act_mem (a : c.finish.Blocks F) :
    act c r (assembleGL c a) ∈ (flagWithWing c r).connectedM := by
  refine (mem_iff c r _).mpr ⟨⟨act_special c r _, ?_⟩, ?_⟩
  · rintro (i|i) j h <;> rw [rep_act, extend] at h
    · refine ⟨i, le_of_eq (of_not_not fun hn => h ?_), rfl⟩
      exact pack_ne c (fun b => (a b).val) i j hn
    · exact (h rfl).elim
  · rintro (i|i) j h <;> rw [rep_act, extend] at h
    · exact (h rfl).elim
    · refine ⟨i, le_of_eq (of_not_not fun hn => h ?_), rfl⟩
      exact pack_ne c (fun b => ((a b)⁻¹).val) j i (Ne.symm hn)

def extract (g : full m d) : BlocksMat c F := blockDiag' (rep c r g).toBlocks₁₁

variable {c r}

/-- The upper bounds for the opposite flag applied to the inverse give the reverse
bounds on the blocks of the left action. -/
theorem left_eq {g : full m d} (hg : g ∈ (flagWithWing c r).connectedM) (i j : I c) :
    rep c r g (.inl i) (.inl j) = pack c (extract c r g) i j := by
  by_cases he : i.1 = j.1
  · rcases i with ⟨b,i⟩
    rcases j with ⟨b',j⟩
    change b = b' at he
    subst b'
    rw [pack_eq]; rfl
  rw [pack_ne c _ i j he]
  by_contra hn
  obtain ⟨k,hk,ek⟩ := ((mem_iff c r g).mp hg).1.2 _ _ hn
  cases Sum.inl.inj ek
  rw [rep_dual, Sum.swap_inl, Sum.swap_inl] at hn
  obtain ⟨l,hl,el⟩ := ((mem_iff c r g⁻¹).mp (Subgroup.inv_mem _ hg)).2 _ _ hn
  cases Sum.inr.inj el
  exact he (le_antisymm hk hl)

theorem rep_eq {g : full m d} (hg : g ∈ (flagWithWing c r).connectedM) :
    rep c r g = fromBlocks (pack c (extract c r g)) 0 0 (pack c (extract c r g⁻¹))ᵀ := by
  ext (i|i) (j|j)
  · exact left_eq hg i j
  · change rep c r g _ _ = 0
    by_contra hn
    obtain ⟨_,_,h⟩ := ((mem_iff c r g).mp hg).2 _ _ hn
    cases h
  · change rep c r g _ _ = 0
    by_contra hn
    obtain ⟨_,_,h⟩ := ((mem_iff c r g).mp hg).1.2 _ _ hn
    cases h
  · rw [rep_dual]
    exact left_eq (Subgroup.inv_mem _ hg) j i

theorem extract_mul_inv {g : full m d} (hg : g ∈ (flagWithWing c r).connectedM) :
    extract c r g * extract c r g⁻¹ = 1 := by
  have h : rep c r g * rep c r g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rw [rep_eq hg, rep_eq (Subgroup.inv_mem _ hg), fromBlocks_multiply, ← fromBlocks_one] at h
  apply pack_inj c
  rw [map_mul, map_one]
  simpa using (fromBlocks_inj.mp h).1

variable (c r)

def embed : c.finish.Blocks F →* (flagWithWing c r).connectedM where
  toFun a := ⟨act c r (assembleGL c a), act_mem c r a⟩
  map_one' := by
    apply Subtype.ext
    apply rep_inj c r
    change rep c r (act c r (assembleGL c 1)) = rep c r 1
    rw [rep_act, map_one, extend_one, map_one]
  map_mul' a b := by
    apply Subtype.ext
    apply rep_inj c r
    change rep c r (act c r (assembleGL c (a*b))) =
      rep c r (act c r (assembleGL c a) * act c r (assembleGL c b))
    rw [map_mul, map_mul, rep_act, rep_act, rep_act, extend_mul]

theorem rep_embed (a : c.finish.Blocks F) :
    rep c r (embed c r a).val = extend c (assembleGL c a) := rep_act c r _

theorem bijective : Function.Bijective (embed c r) := by
  constructor
  · intro a b e
    have h := congrArg (fun x : (flagWithWing c r).connectedM => rep c r x.val) e
    rw [rep_embed, rep_embed, extend, extend] at h
    have he : (fun i => (a i).val) = fun i => (b i).val := pack_inj c (fromBlocks_inj.mp h).1
    exact funext fun i => Units.ext (congrFun he i)
  · rintro ⟨g,hg⟩
    have h : extract c r g⁻¹ * extract c r g = 1 := by
      simpa only [inv_inv] using extract_mul_inv (Subgroup.inv_mem _ hg)
    let a : c.finish.Blocks F := fun i => ⟨extract c r g i, extract c r g⁻¹ i,
      congrFun (extract_mul_inv hg) i, congrFun h i⟩
    refine ⟨a, Subtype.ext (rep_inj c r ?_)⟩
    change rep c r (embed c r a).val = rep c r g
    rw [rep_embed, rep_eq hg]
    rfl

/-! ## The coordinate formula on all vectors -/

omit [CharZero F] in
theorem pack_mulVec (a : BlocksMat c F) (v : I c → F) (b : c.finish.ends)
    (i : Fin (c.finish.width b)) : (pack c a *ᵥ v) ⟨b,i⟩ = ∑ j, a b i j * v ⟨b,j⟩ := by
  rw [mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_eq_single b]
  · simp only [pack_eq]
  · intro b' hb'
    exact Finset.sum_eq_zero fun j _ => by rw [pack_ne c a _ _ (Ne.symm hb'), zero_mul]

theorem embed_apply (a : c.finish.Blocks F) (x : Space m F) :
    (embed c r a).val.val x = c.wingAction r a x := by
  have hinv : ((assembleGL c a)⁻¹).valᵀ = pack c (fun b => ((a b)⁻¹).valᵀ) :=
    blockDiagonal'_transpose (fun b => ((a b)⁻¹).val)
  have hval : (assembleGL c a).val = pack c (fun b => (a b).val) := rfl
  change toLin (basis c r) (basis c r) (extend c (assembleGL c a)) x = _
  rw [toLin_apply, extend, hinv, hval, fromBlocks_mulVec, zero_mulVec, zero_mulVec,
    zero_add, add_zero, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]
  simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, pack_mulVec, Finset.sum_smul,
    coord, basis_eq, Sum.swap_inl, Sum.swap_inr, transpose_apply]
  unfold Cuts.wingAction Cuts.pairedAction
  simp only [Finset.sum_add_distrib]
  rfl

/-! ## The essential wing -/

omit [CharZero F] in
theorem epsilon_pair : epsilon m d ∈ pairNormalizer m d := by
  have keep (k : ℕ) : epsilon m d ∈ (form m d).siegelParabolic (flag m F k) ∧
      epsilon m d ∈ (form m d).siegelParabolic (oppositeFlag m F k) := by
    constructor <;> apply mem_siegelParabolic_of_le <;> intro x hx
    all_goals
      have h0 : x (.inr none) = 0 := by
        induction hx using Submodule.span_induction with
        | mem x h => obtain ⟨i, _, rfl⟩ := h; simp
        | zero => rfl
        | add x y _ _ hx hy => simp [hx, hy]
        | smul a x _ hx => simp [hx]
      have e : (epsilon m d).val x = x := by
        funext i
        by_cases hi : i = .inr none
        · simp [epsilon, reflect, hi, h0]
        · simp [epsilon, reflect, hi]
      rwa [e]
  have borel_mem (g : full m d) : g ∈ standardBorel m d ↔ g ∈ special m d ∧
      ∀ k : Fin (m+1), g ∈ (form m d).siegelParabolic (flag m F k.val) := by
    constructor
    · rintro ⟨g,hg,rfl⟩
      have hh : g ∈ borel m d := hg
      unfold borel at hh
      rw [Subgroup.mem_iInf] at hh
      exact ⟨g.property, hh⟩
    · rintro ⟨hg,h⟩
      exact ⟨⟨g,hg⟩, Subgroup.mem_iInf.mpr h, rfl⟩
  have norm (g : full m d) : g ∈ standardBorel m d ↔
      epsilon m d * g * (epsilon m d)⁻¹ ∈ standardBorel m d := by
    rw [borel_mem, borel_mem, MonoidHom.mem_ker, MonoidHom.mem_ker, map_mul, map_mul,
      map_inv, mul_comm (det m d (epsilon m d)), mul_assoc, mul_inv_cancel, mul_one]
    apply and_congr_right'
    apply forall_congr'
    intro i
    rw [mul_mem_cancel_right (inv_mem (keep i.val).1), mul_mem_cancel_left (keep i.val).1]
  refine ⟨Subgroup.mem_normalizer_iff.mpr ?_, Subgroup.mem_normalizer_iff.mpr norm⟩
  intro g
  simp only [standardTorus, Subgroup.mem_inf, Subgroup.mem_iInf, ← norm g]
  apply and_congr_right'
  apply forall_congr'
  intro i
  rw [mul_mem_cancel_right (inv_mem (keep i.val).2), mul_mem_cancel_left (keep i.val).2]

/-- A transposition on the left half. Its dual transposition acts on the right. -/
def swapGL (p q : I c) : GeneralLinearGroup (I c) F := by
  let A : Matrix (I c) (I c) F := of fun i j => if i = Equiv.swap p q j then 1 else 0
  have h : A * A = 1 := by
    ext i j
    simp [A, mul_apply, one_apply]
  exact ⟨A,A,h,h⟩

theorem mem_connectedP (g : full m d) : g ∈ (flagWithWing c r).connectedP ↔
    g ∈ special m d ∧ Upper c r g Sum.inl := by
  simp only [StandardFlag.connectedP, Subgroup.mem_inf, Subgroup.mem_iInf, (spaces c r).1,
    Set.forall_mem_range, upper_iff]

theorem swap_mem (p q : I c) (hpq : p.1 = q.1) :
    act c r (swapGL c p q) ∈ (flagWithWing c r).connectedP := by
  refine (mem_connectedP c r _).mpr ⟨act_special c r _, ?_⟩
  rintro (i|i) j h <;> rw [rep_act, extend] at h
  · change (if i = Equiv.swap p q j then (1 : F) else 0) ≠ 0 at h
    have hi : i = Equiv.swap p q j := by simpa using h
    refine ⟨i, ?_, rfl⟩
    rw [hi, Equiv.swap_apply_def]
    split_ifs <;> subst_vars <;> simp [hpq]
  · exact (h rfl).elim

theorem swap_left (p q : I c) :
    (act c r (swapGL c p q)).val (basis c r (.inl p)) = basis c r (.inl q) := by
  apply (basis c r).repr.injective
  ext (i|i) <;> rw [← rep_apply, rep_act, extend, Basis.repr_self, Finsupp.single_apply]
  · change (if i = Equiv.swap p q p then (1 : F) else 0) = _
    simp [eq_comm]
  · simp

/-- In the last block exchange the first position after the common cuts with the
middle position. Conjugation by the reflection breaks preservation of the wing. -/
theorem not_stable (hl : c.last < m) : ¬(flagWithWing c r).Stable := by
  obtain ⟨p, hp⟩ := pos_surj c c.last hl.le
  obtain ⟨q, hq⟩ := pos_surj c m le_rfl
  have final (i : I c) (hi : c.last ≤ pos c i) : i.1.val = m+1 := by
    rcases Finset.mem_insert.mp i.1.property with h|h
    · exact h
    · have hle : i.1.val ≤ c.last := Finset.le_sup (f := id) h
      exact ((pos_lt i).not_ge (hle.trans hi)).elim
  have hpq : p.1 = q.1 := Subtype.ext ((final p hp.ge).trans
    (final q (hl.le.trans hq.ge)).symm)
  intro hs
  have hn := hs epsilon_pair
  have hg := (Subgroup.mem_normalizer_iff.mp hn _).mp (swap_mem c r p q hpq)
  have hpres := ((mem_connectedP c r _).mp hg).2
  have he : ((epsilon m d)⁻¹).val (basis c r (.inl p)) = basis c r (.inl p) := by
    change reflect m F _ = _
    funext i
    rcases i with (_|i)|(_|i) <;> simp [basis_eq, axis, Cuts.leftAxis, hp, hl, reflect]
  have hq' : (epsilon m d).val (basis c r (.inl q)) = basis c r (.inr q) := by
    change reflect m F _ = _
    funext i
    rcases i with (_|i)|(_|i) <;>
      simp [basis_eq, axis, Cuts.leftAxis, Cuts.rightAxis, hq, reflect, neg_div]
  obtain ⟨_,_,e⟩ := hpres (.inr q) p (by
    rw [rep_apply]
    change (basis c r).repr ((epsilon m d).val ((act c r (swapGL c p q)).val
      (((epsilon m d)⁻¹).val (basis c r (.inl p))))) (.inr q) ≠ 0
    rw [he, swap_left, hq']
    simp)
  cases e

end Wing

open Wing in
/-- The split GL product acts by the prescribed paired formula on the connected Levi,
and fills the extended Levi whenever the wing is essential. -/
theorem wingLevi : WingLeviStatement := by
  intro F _ _ m d c r
  have connected : ∃ e : c.finish.Blocks F ≃* (flagWithWing c r).connectedM,
      ∀ a x, (e a).val.val x = c.wingAction r a x :=
    ⟨MulEquiv.ofBijective (embed c r) (bijective c r), embed_apply c r⟩
  refine ⟨connected, fun hl => ?_⟩
  have h : (flagWithWing c r).levi = (flagWithWing c r).connectedM := by
    simp [StandardFlag.levi, StandardFlag.extend, not_stable c r hl]
  change ∃ e : c.finish.Blocks F ≃* (flagWithWing c r).levi,
      ∀ a x, (e a).val.val x = c.wingAction r a x
  rwa [h]

end Langlands.Endoscopy.EvenOrthogonal
