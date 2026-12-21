import Langlands.Endoscopy.Classical.TitsUnitaryBased
import Langlands.Endoscopy.Classical.TitsUnitaryProof
import Langlands.Endoscopy.Classical.TitsBCClassificationProof

/-! # Levi and Borel pair transporters for quasi-split unitary groups -/

noncomputable section
namespace Langlands.Endoscopy.ClassicalTits.Unitary
namespace Transporter

open SplitBC (Family size Index cutLabel cutLabel_monotone cutLabel_isSelfDual)
open EvenOrthogonal (Cuts)
open QuasiSplitUnitary
open BC.Transporter (Ordered sort ordered_unique ordered_rev pow_inj)
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints

universe u v

section Steps

open GeneralLinear GeneralLinear.UpperUnipotent Whittaker.UpperUnipotentCharacter
open SelfDualBlocks

variable {r : ℕ} {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]

/-- The word `x y² x` is symmetric in two positive simple root elements,
even for neighboring roots. -/
theorem symmetric_word (i j : Fin r) (a : L) :
    let x := adjacentUnit i a
    let y := adjacentUnit j a
    x * (y * y) * x = y * (x * x) * y := by
  let X (k : Fin r) := Matrix.single k.castSucc k.succ a
  have sq (k : Fin r) : X k * X k = 0 := by
    simp [X, Matrix.single_mul_single_of_ne, Fin.castSucc_lt_succ.ne']
  have triple (k l : Fin r) : X k * X l * X k = 0 := by
    have h : ¬(l.castSucc = k.succ ∧ l.succ = k.castSucc) := by
      rintro ⟨e, f⟩
      exact Fin.castSucc_lt_succ.not_ge (e ▸ f ▸ (Fin.castSucc_lt_succ (i := l)).le)
    rw [show X k = Matrix.single k.castSucc k.succ a from rfl, Matrix.single_mul_mul_single]
    simp [X, h]
  apply Subtype.ext
  apply Units.ext
  change (1 + X i) * ((1 + X j) * (1 + X j)) * (1 + X i) =
    (1 + X j) * ((1 + X i) * (1 + X i)) * (1 + X j)
  simp only [add_mul, mul_add, one_mul, mul_one, sq, add_zero, triple]
  ac_rfl

theorem step_succ [CharZero L] (σ : L ≃ₐ[K] L) (hσ : σ * σ = 1)
    {l : Fin (r + 1) → ℤ} (hl : IsSelfDual l) (hm : Monotone l)
    (i : Fin r) (he : l i.castSucc = l i.succ) :
    ∃ g : groupOf σ (r + 1), IsBlockDiagonal l g.val.val ∧
      (∀ x y, y < x → g.val.val x y = 0) ∧ g.val.val i.castSucc i.succ ≠ 0 := by
  let X (j : Fin r) := adjacentUnit j (1 : L)
  let g := X i * (X i.rev * X i.rev) * X i
  have hfix : upperTwist σ hσ _ g = g := by
    simp only [g, X, map_mul, upperTwist_adjacentUnit, map_one, Fin.rev_rev]
    exact symmetric_word i.rev i 1
  have hg : g.val ∈ groupOf σ (r + 1) :=
    (mem_groupOf_iff_fixed σ hσ _).mpr (congrArg Subtype.val hfix)
  refine ⟨⟨_, hg⟩, ?_, fun _ _ h => entry_eq_zero g h, ?_⟩
  · let M := (shape l).leviSubgroup L
    have hb (j : Fin r) (h : l j.castSucc = l j.succ) : (X j).val ∈ M := by
      apply (mem_leviSubgroup_iff L hm _).mpr
      intro x y hxy
      change Matrix.transvection j.castSucc j.succ (1 : L) x y = 0
      have hne : x ≠ y := fun e => hxy (congrArg l e)
      have hn : ¬(j.castSucc = x ∧ j.succ = y) := by rintro ⟨rfl, rfl⟩; exact hxy h
      simp [transvection_apply, hne, hn]
    have hx := hb i he
    have hy := hb i.rev (by rw [← Fin.rev_succ, ← Fin.rev_castSucc, hl, hl, he])
    exact (mem_leviSubgroup_iff L hm _).mp (M.mul_mem (M.mul_mem hx (M.mul_mem hy hy)) hx)
  · change g.val i.castSucc i.succ ≠ 0
    have h (j : Fin r) : (X j).val i.castSucc i.succ = if j = i then 1 else 0 := by
      change Matrix.transvection j.castSucc j.succ (1 : L) _ _ = _
      simp [transvection_apply, Fin.castSucc_lt_succ.ne]
    simp only [g, mul_adjacent_entry, h, ite_true]
    split <;> norm_num

theorem step_raw [CharZero L] (σ : L ≃ₐ[K] L) (hσ : σ * σ = 1)
    {l : Fin r → ℤ} (hl : IsSelfDual l) (hm : Monotone l)
    (i j : Fin r) (h : i.val + 1 = j.val) (he : l i = l j) :
    ∃ g : groupOf σ r, IsBlockDiagonal l g.val.val ∧
      (∀ x y, y < x → g.val.val x y = 0) ∧ g.val.val i j ≠ 0 := by
  cases r with
  | zero => exact Fin.elim0 i
  | succ r =>
    let k : Fin r := ⟨i.val, by omega⟩
    have ei : i = k.castSucc := rfl
    have ej : j = k.succ := Fin.ext h.symm
    rw [ei, ej] at he ⊢
    exact step_succ σ hσ hl hm k he

end Steps

variable {b : Family} {n : ℕ} {c d : Cuts n} {a : Signed (size b n)}

/-! ### Positive coroots and order in a label fiber -/

theorem pos_iff (x : Lattice (size b n)) : x ∈ (level b c).pos ↔
    ∃ i j : Index b n, i < j ∧ cutLabel b c i = cutLabel b c j ∧ axis i - axis j = x := by
  have hp : x ∈ positive .linear (size b n) ↔ ∃ i j, i < j ∧ axis i - axis j = x := by
    simp [positive]
  rw [Levi.pos, Finset.mem_filter, hp]
  constructor
  · rintro ⟨⟨i, j, hij, rfl⟩, h⟩
    exact ⟨i, j, hij, by simpa only [sub_dotProduct, axis, single_dotProduct, one_mul,
      level, sub_eq_zero, neg_inj] using h, rfl⟩
  · rintro ⟨i, j, hij, h, rfl⟩
    exact ⟨⟨i, j, hij, rfl⟩, by simp [sub_dotProduct, axis, level, h]⟩

theorem act_diff (ha : a.valid .linear) (i j : Index b n) :
    a.act (axis i - axis j) = axis (a.perm i) - axis (a.perm j) := by
  simp [Coroot.act_axis, ha rfl]

theorem relative_order (hr : (level b c).Relative (level b d) a) :
    Ordered (cutLabel b c) a.perm := by
  intro i j he hij
  have h := hr.act_mem_pos_iff.mpr ((pos_iff _).mpr ⟨i, j, hij, he, rfl⟩)
  rw [act_diff hr.1] at h
  have ht := Coroot.height_pos (Finset.mem_filter.mp h).1
  simp only [sub_dotProduct, axis, single_dotProduct, one_mul] at ht
  omega

theorem relative_of_order (ha : a.valid .linear) (hr : ∀ i, a.perm i.rev = (a.perm i).rev)
    (ho : Ordered (cutLabel b c) a.perm)
    (hl : ∀ i j, cutLabel b c i = cutLabel b c j ↔
      cutLabel b d (a.perm i) = cutLabel b d (a.perm j)) :
    (level b c).Relative (level b d) a := by
  have apply_perm (x : Lattice (size b n)) (i : Index b n) : a.act x (a.perm i) = x i := by
    simp [Signed.act, ha rfl]
  refine ⟨ha, ?_, ?_⟩
  · intro x
    funext i
    obtain ⟨i, rfl⟩ := a.perm.surjective i
    rw [apply_perm]
    change -x i.rev = -a.act x (a.perm i).rev
    rw [← hr, apply_perm]
  · ext x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, j, hij, he, rfl⟩ := (pos_iff _).mp hy
      exact (pos_iff _).mpr ⟨_, _, ho i j he hij, (hl i j).mp he, (act_diff ha i j).symm⟩
    · intro hx
      obtain ⟨i, j, hij, he, rfl⟩ := (pos_iff _).mp hx
      obtain ⟨i, rfl⟩ := a.perm.surjective i
      obtain ⟨j, rfl⟩ := a.perm.surjective j
      have eq := (hl i j).mpr he
      have lt : i < j := by
        rcases lt_trichotomy i j with h | rfl | h
        · exact h
        · exact (lt_irrefl _ hij).elim
        · exact (lt_asymm hij (ho _ _ eq.symm h)).elim
      exact ⟨_, (pos_iff _).mpr ⟨i, j, lt, eq, rfl⟩, act_diff ha _ _⟩

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : PadicField.{v} p}
  [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]

attribute [local instance] SplitBC.padic_charZero

abbrev G (F : PadicField.{u} p) (E : PadicField.{v} p) [Algebra F.Carrier E.Carrier]
    [Algebra.IsQuadraticExtension F.Carrier E.Carrier] (b : Family) (n : ℕ) := ↥(points F E b n)

abbrev M (F : PadicField.{u} p) (E : PadicField.{v} p) [Algebra F.Carrier E.Carrier]
    [Algebra.IsQuadraticExtension F.Carrier E.Carrier] (b : Family) (c : Cuts n) :=
  (standardParabolic F E b c).M ⊓ (frame F E b n).connected

variable {g m : G F E b n}

theorem read_mul (g m : G F E b n) :
    (frame F E b n).read (g * m) = (frame F E b n).read g * (frame F E b n).read m := rfl

theorem read_inj : Function.Injective (frame F E b n).read :=
  fun _ _ he => Subtype.ext (Units.ext he)

theorem mem (g : G F E b n) : g ∈ M F E b c ↔
    SelfDualBlocks.IsBlockDiagonal (cutLabel b c) ((frame F E b n).read g) := by
  rw [M, show (frame F E b n).connected = ⊤ from rfl, inf_top_eq]
  exact mem_levi F E b c g

theorem diag_mem (c : Cuts n) (hd : (frame F E b n).Diagonal g) : g ∈ M F E b c :=
  (mem g).mpr fun i j h => hd i j (fun e => h (congrArg _ e))

theorem step (i j : Index b n) (h : i.val + 1 = j.val) (he : cutLabel b c i = cutLabel b c j) :
    ∃ g ∈ M F E b c, (frame F E b n).Upper g ∧ (frame F E b n).read g i j ≠ 0 := by
  simp only [mem]
  exact step_raw (conjugation F E) (conjugation_sq F E) (cutLabel_isSelfDual c)
    (cutLabel_monotone c) i j h he

/-- Opposite integral exponents give diagonal rational points of the unitary group. -/
theorem torus (l : Index b n → ℤ) (hl : SelfDualBlocks.IsSelfDual l) :
    ∃ g : G F E b n, (frame F E b n).read g = Matrix.diagonal (fun i => (2 : E.Carrier) ^ l i) := by
  let t (i : Index b n) := (2 : E.Carrier) ^ l i
  have ht (i) : t i ≠ 0 := zpow_ne_zero _ two_ne_zero
  let u : GeneralLinear (size b n) E.Carrier :=
    ⟨Matrix.diagonal t, Matrix.diagonal (fun i => (t i)⁻¹),
      by simp [Matrix.diagonal_mul_diagonal, ht], by simp [Matrix.diagonal_mul_diagonal, ht]⟩
  refine ⟨⟨u, ?_⟩, rfl⟩
  rw [points, mem_groupOf_iff_fixed _ (conjugation_sq F E), Units.ext_iff]
  ext i j
  rw [glTwist_entry]
  change _ * (conjugation F E) (Matrix.diagonal (fun i => (t i)⁻¹) j.rev i.rev) =
    Matrix.diagonal t i j
  by_cases h : i = j
  · subst j
    simp [t, hl i, zpow_neg, ← mul_pow, map_zpow₀, map_ofNat]
  · simp [h, Ne.symm h]

theorem regular : ∃ z : G F E b n, ∃ f : Index b n → E.Carrier, Function.Injective f ∧
    (frame F E b n).read z = Matrix.diagonal f := by
  let l : Index b n → ℤ := fun i => (i.val : ℤ) - i.rev.val
  have hl : SelfDualBlocks.IsSelfDual l := fun i => by simp [l]
  have hi : Function.Injective l := by
    intro i j h
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    simp only [l, Fin.val_rev] at h
    omega
  obtain ⟨z, hz⟩ := torus (F := F) (E := E) l hl
  exact ⟨z, _, (pow_inj E).comp hi, hz⟩

/-- A transitive relation tested on successive positions holds throughout a block. -/
theorem chain (R : Index b n → Index b n → Prop) (tr : ∀ i j k, R i j → R j k → R i k)
    (hs : ∀ i j, i.val + 1 = j.val → cutLabel b c i = cutLabel b c j → R i j)
    (i j : Index b n) (he : cutLabel b c i = cutLabel b c j) (hlt : i < j) : R i j := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [Fin.lt_def] at hlt
    by_cases h : i.val + 1 = j.val
    · exact hs i j h he
    let k : Index b n := ⟨j.val - 1, by omega⟩
    have hik : i < k := by rw [Fin.lt_def]; dsimp [k]; omega
    have hkj : k < j := by rw [Fin.lt_def]; dsimp [k]; omega
    have e : cutLabel b c i = cutLabel b c k := le_antisymm (cutLabel_monotone c hik.le)
      ((cutLabel_monotone c hkj.le).trans he.ge)
    exact tr i k j (ih k hkj e hik) (hs k j (by dsimp [k]; omega) (e.symm.trans he))

theorem transversal (g : G F E b n) :
    ∃ P : Equiv.Perm (Index b n), ∀ i, (frame F E b n).read g (P i) i ≠ 0 := by
  classical
  have hdet : ((frame F E b n).read g).det ≠ 0 := by
    exact (Matrix.isUnit_iff_isUnit_det _ |>.mp g.val.isUnit).ne_zero
  rw [Matrix.det_apply'] at hdet
  obtain ⟨P, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  refine ⟨P, fun i hi => hp ?_⟩
  apply mul_eq_zero_of_right
  exact Finset.prod_eq_zero (Finset.mem_univ i) hi

theorem conjugate (g m : G F E b n) :
    (frame F E b n).read g * (frame F E b n).read m =
      (frame F E b n).read (g * m * g⁻¹) * (frame F E b n).read g := by
  rw [← read_mul, ← read_mul, inv_mul_cancel_right]

theorem diag_of_eq {f : Index b n → E.Carrier} (h : (frame F E b n).read g = Matrix.diagonal f) :
    (frame F E b n).Diagonal g := by
  intro i j he
  rw [h]
  exact Matrix.diagonal_apply_ne f he

theorem diag_eq (hd : (frame F E b n).Diagonal g) :
    ∃ f, (frame F E b n).read g = Matrix.diagonal f := by
  refine ⟨fun i => (frame F E b n).read g i i, ?_⟩
  ext i j
  by_cases h : i = j
  · subst j; rw [Matrix.diagonal_apply_eq]
  · rw [hd i j h, Matrix.diagonal_apply_ne _ h]

theorem intertwine {r : ℕ} {K : Type*} [Field K] {X : Matrix (Fin r) (Fin r) K} {s t : Fin r → K}
    (h : X * Matrix.diagonal s = Matrix.diagonal t * X) {i j : Fin r} (he : X i j ≠ 0) :
    s j = t i := by
  have hh := congrArg (fun Y : Matrix (Fin r) (Fin r) K => Y i j) h
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm] at hh
  exact mul_right_cancel₀ he hh

/-! ### Matching blocks by their central characters -/

theorem central_diag (h : ∀ m ∈ M F E b c, m * g = g * m) :
    ∃ f : Index b n → E.Carrier, (frame F E b n).read g = Matrix.diagonal f ∧
      ∀ i j, cutLabel b c i = cutLabel b c j → f i = f j := by
  obtain ⟨z, t, ht, hz⟩ := regular (F := F) (E := E) (b := b) (n := n)
  have e (m) (hm : m ∈ M F E b c) := congrArg (frame F E b n).read (h m hm)
  have hd : (frame F E b n).Diagonal g := by
    have eq := e z (diag_mem c (diag_of_eq hz))
    rw [read_mul, read_mul, hz] at eq
    intro i j hij
    by_contra hne
    exact hij (ht (intertwine eq.symm hne).symm)
  obtain ⟨f, hf⟩ := diag_eq hd
  have aux (i j : Index b n) (hij : i.val + 1 = j.val)
      (he : cutLabel b c i = cutLabel b c j) : f i = f j := by
    obtain ⟨m, hm, _, hn⟩ := step (F := F) (E := E) i j hij he
    have eq := e m hm
    rw [read_mul, read_mul, hf] at eq
    exact (intertwine eq hn).symm
  have hh := chain (fun i j => f i = f j) (fun _ _ _ => Eq.trans) aux
  refine ⟨f, hf, fun i j he => ?_⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact hh i j he hlt
  · rfl
  · exact (hh j i he.symm hgt).symm

abbrev Carries (c d : Cuts n) (g : G F E b n) :=
  (frame F E b n).CarriesConnected (standardParabolic F E b c) (standardParabolic F E b d) g
abbrev Based (c d : Cuts n) (g : G F E b n) :=
  (frame F E b n).Based (standardParabolic F E b c) (standardParabolic F E b d) g

theorem carries_inv (hg : Carries c d g) : Carries d c g⁻¹ := by
  intro m
  simpa only [_root_.inv_inv, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] using
    (hg (g⁻¹ * m * g)).symm

/-- Compare a central diagonal point with its conjugate along every nonzero
entry of both the transporter and its inverse. -/
theorem central_test (hg : Carries c d g) :
    ∃ f : Index b n → E.Carrier,
      (∀ i j, cutLabel b d i = cutLabel b d j → f i = f j) ∧
      (∀ i j, (frame F E b n).read g i j ≠ 0 → (2 : E.Carrier) ^ cutLabel b c j = f i) ∧
      (∀ i j, (frame F E b n).read g⁻¹ i j ≠ 0 → f j = (2 : E.Carrier) ^ cutLabel b c i) := by
  obtain ⟨z, hz⟩ := torus (F := F) (E := E) (b := b) _ (cutLabel_isSelfDual c)
  have hc (m) (hm : m ∈ M F E b c) : m * z = z * m := by
    apply read_inj
    rw [read_mul, read_mul, hz]
    ext i j
    erw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : cutLabel b c i = cutLabel b c j
    · rw [h, mul_comm]
    · erw [(mem m).mp hm _ _ h, mul_zero, zero_mul]
  have hh : ∀ m ∈ M F E b d, m * (g * z * g⁻¹) = (g * z * g⁻¹) * m := by
    intro m hm
    have eq := hc _ ((carries_inv hg m).mp hm)
    rw [inv_inv] at eq
    have he := congrArg (fun x => g * x * g⁻¹) eq
    group at he ⊢
    exact he
  obtain ⟨f, hf, he⟩ := central_diag hh
  refine ⟨f, he, ?_, ?_⟩
  · have e := conjugate g z
    rw [hz, hf] at e
    exact fun _ _ => intertwine e
  · have e := conjugate g⁻¹ (g * z * g⁻¹)
    rw [inv_inv, ← mul_assoc g⁻¹, ← mul_assoc g⁻¹, inv_mul_cancel, one_mul,
      inv_mul_cancel_right, hf, hz] at e
    exact fun _ _ => intertwine e

/-- The pinned inverse transpose detects the mirrored support in the inverse. -/
theorem mirror {i x : Index b n} (h : (frame F E b n).read g i x ≠ 0) :
    (frame F E b n).read g⁻¹ x.rev i.rev ≠ 0 := by
  intro e
  have hfix := (mem_groupOf_iff_fixed _ (conjugation_sq F E) g.val).mp g.property
  have he := glTwist_entry (conjugation F E) (conjugation_sq F E) g.val i x
  change g.val⁻¹ x.rev i.rev = 0 at e
  rw [hfix, e, map_zero, mul_zero] at he
  exact h he

theorem support (hg : Carries c d g) :
    (∀ i j x y, (frame F E b n).read g i x ≠ 0 → (frame F E b n).read g j y ≠ 0 →
      (cutLabel b c x = cutLabel b c y ↔ cutLabel b d i = cutLabel b d j)) ∧
    ∀ i j x, (frame F E b n).read g i x ≠ 0 → (frame F E b n).read g j x.rev ≠ 0 →
      cutLabel b d j = -cutLabel b d i := by
  obtain ⟨f, hf, e, _⟩ := central_test hg
  obtain ⟨t, ht, u, v⟩ := central_test (carries_inv hg)
  rw [inv_inv] at v
  constructor
  · intro i j x y hx hy
    constructor
    · intro he
      exact pow_inj E ((v _ _ hx).symm.trans ((ht _ _ he).trans (v _ _ hy)))
    · intro he
      exact pow_inj E ((e _ _ hx).trans ((hf _ _ he).trans (e _ _ hy).symm))
  · intro i j x hx hy
    rw [← cutLabel_isSelfDual d i]
    exact pow_inj E ((v _ _ hy).symm.trans (u _ _ (mirror hx)).symm)

/-! ### Monomial transporters -/

/-- One nonzero entry in each column, along `P`. -/
def Along (P : Equiv.Perm (Index b n)) (g : G F E b n) : Prop :=
  ∀ i j, (frame F E b n).read g i j ≠ 0 ↔ P j = i

variable {P : Equiv.Perm (Index b n)}

theorem along_of_based (hg : Based c d g) (h : ∀ i, (frame F E b n).read g (P i) i ≠ 0) :
    Along P g := by
  obtain ⟨z, f, hf, hz⟩ := regular (F := F) (E := E) (b := b) (n := n)
  have hd := diag_of_eq hz
  obtain ⟨t, ht⟩ := diag_eq ((hg.2 z (diag_mem c hd)).2.mp hd)
  have e := conjugate g z
  rw [hz, ht] at e
  intro i j
  obtain ⟨i, rfl⟩ := P.surjective i
  constructor
  · intro hne
    exact congrArg P (hf ((intertwine e hne).trans (intertwine e (h i)).symm))
  · rintro he; rw [← he]; exact h _

theorem along_matrix (ha : a.valid .linear)
    (he : (frame F E b n).read g = matrix .linear E.Carrier a) : Along a.perm g := by
  intro i j
  rw [he, matrix_eq_lift E ha]
  erw [lift_entry E a.perm i j]
  simp
  exact eq_comm

theorem Along.mul_left (h : Along P g) (m : G F E b n) (i j : Index b n) :
    (frame F E b n).read (g * m) (P i) j =
      (frame F E b n).read g (P i) i * (frame F E b n).read m i j := by
  rw [read_mul]
  erw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro x _ hx
    erw [not_ne_iff.mp (mt (h _ _).mp (P.injective.ne hx)), zero_mul]
  · exact fun hn => (hn (Finset.mem_univ i)).elim

theorem Along.conj (h : Along P g) (m : G F E b n) (i j : Index b n) :
    (frame F E b n).read (g * m * g⁻¹) (P i) (P j) = 0 ↔ (frame F E b n).read m i j = 0 := by
  have e := h.mul_left m i j
  rw [read_mul, conjugate] at e
  erw [Matrix.mul_apply, Finset.sum_eq_single (P j)] at e
  · constructor
    · intro hz
      have he := e.symm.trans (mul_eq_zero_of_left hz _)
      exact (mul_eq_zero.mp he).resolve_left ((h _ _).mpr rfl)
    · intro hz
      have he := e.trans (mul_eq_zero_of_right _ hz)
      exact (mul_eq_zero.mp he).resolve_right ((h _ _).mpr rfl)
  · intro x _ hx
    erw [not_ne_iff.mp (mt (h _ _).mp hx.symm), mul_zero]
  · exact fun hn => (hn (Finset.mem_univ (P j))).elim

theorem ordered_of_based (hg : Based c d g) (h : Along P g) : Ordered (cutLabel b c) P := by
  apply chain (fun i j => P i < P j) (fun _ _ _ => lt_trans)
  intro i j hij he
  obtain ⟨m, hm, hu, hn⟩ := step (F := F) (E := E) i j hij he
  have hne : P i ≠ P j := P.injective.ne (by rw [Ne, Fin.ext_iff]; omega)
  exact lt_of_not_ge fun hle => hn ((h.conj m i j).mp
    ((hg.2 m hm).1.mp hu _ _ (lt_of_le_of_ne hle hne.symm)))

theorem based_of_ordered (hg : Carries c d g) (h : Along P g) (ho : Ordered (cutLabel b c) P) :
    Based c d g := by
  refine ⟨hg, fun m hm => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · intro hu i j hij
    obtain ⟨i, rfl⟩ := P.surjective i
    obtain ⟨j, rfl⟩ := P.surjective j
    apply (h.conj m i j).mpr
    by_cases he : cutLabel b c i = cutLabel b c j
    · apply hu
      apply lt_of_not_ge
      intro hle
      rcases hle.eq_or_lt with e | e
      · exact hij.ne (congrArg P e.symm)
      · exact hij.not_ge (ho i j he e).le
    · exact (mem m).mp hm i j he
  · intro hu i j hij
    by_cases he : cutLabel b c i = cutLabel b c j
    · exact (h.conj m i j).mp (hu _ _ (ho j i he.symm hij))
    · exact (mem m).mp hm i j he
  · intro hd i j hij
    obtain ⟨i, rfl⟩ := P.surjective i
    obtain ⟨j, rfl⟩ := P.surjective j
    exact (h.conj m i j).mpr (hd i j (fun e => hij (congrArg P e)))
  · exact fun hd i j hij => (h.conj m i j).mp (hd _ _ (P.injective.ne hij))

/-! ### The two quotient descriptions -/

def Factors (c d : Cuts n) (g : G F E b n) (a : Signed (size b n)) : Prop :=
  (frame F E b n).Allows a ∧ (level b c).Relative (level b d) a ∧
    ∃ m ∈ M F E b c, (frame F E b n).read g = matrix .linear E.Carrier a * (frame F E b n).read m

def DiagFactors (c d : Cuts n) (g : G F E b n) (a : Signed (size b n)) : Prop :=
  (frame F E b n).Allows a ∧ (level b c).Relative (level b d) a ∧
    ∃ m ∈ M F E b c, (frame F E b n).Diagonal m ∧
      (frame F E b n).read g = matrix .linear E.Carrier a * (frame F E b n).read m

theorem DiagFactors.factors (h : DiagFactors c d g a) : Factors c d g a := by
  obtain ⟨ha, hr, m, hm, _, he⟩ := h
  exact ⟨ha, hr, m, hm, he⟩

theorem carries_mul {z : G F E b n} (hz : Carries c d z) (hm : m ∈ M F E b c) :
    Carries c d (z * m) := by
  intro x
  rw [mul_inv_rev, mul_assoc z m x, ← mul_assoc, mul_assoc z (m * x), ← hz]
  change x ∈ M F E b c ↔ m * x * m⁻¹ ∈ M F E b c
  constructor
  · exact fun h => (M F E b c).mul_mem ((M F E b c).mul_mem hm h) ((M F E b c).inv_mem hm)
  · intro h
    have hh := (M F E b c).mul_mem ((M F E b c).mul_mem ((M F E b c).inv_mem hm) h) hm
    simpa only [← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right] using hh

theorem Along.mul_diag {z : G F E b n} (h : Along P z) (hd : (frame F E b n).Diagonal m) :
    Along P (z * m) := by
  obtain ⟨Q, hQ⟩ := transversal (z * m)
  have hh (i j : Index b n) (hne : (frame F E b n).read (z * m) i j ≠ 0) : P j = i := by
    obtain ⟨i, rfl⟩ := P.surjective i
    by_contra h'
    erw [h.mul_left, hd i j (fun e => h' (congrArg P e.symm)), mul_zero] at hne
    exact hne rfl
  intro i j
  refine ⟨hh i j, fun e => ?_⟩
  rw [← e, hh _ _ (hQ j)]
  exact hQ _

theorem allows : (frame F E b n).Allows a := by
  intro he
  cases he

theorem lift_of_relative (hr : (level b c).Relative (level b d) a) :
    ∃ z : G F E b n, (frame F E b n).read z = matrix .linear E.Carrier a ∧ Based c d z := by
  obtain ⟨z, hz, hc, _⟩ := transport F E b c d a allows hr
  exact ⟨z, hz, based_of_ordered hc (along_matrix hr.1 hz) (relative_order hr)⟩

theorem carries_of_factors (hf : Factors c d g a) : Carries c d g := by
  obtain ⟨_, hr, m, hm, he⟩ := hf
  obtain ⟨z, hz, hc⟩ := lift_of_relative (F := F) (E := E) hr
  rw [← hz, ← read_mul] at he
  rw [read_inj he]
  exact carries_mul hc.1 hm

theorem based_of_factors (hf : DiagFactors c d g a) : Based c d g := by
  have hc := carries_of_factors hf.factors
  obtain ⟨_, hr, m, _, hd, he⟩ := hf
  obtain ⟨z, hz, _⟩ := lift_of_relative (F := F) (E := E) hr
  rw [← hz, ← read_mul] at he
  apply based_of_ordered hc (P := a.perm) _ (relative_order hr)
  rw [read_inj he]
  exact (along_matrix hr.1 hz).mul_diag hd

/-- Sorting a determinant transversal determines the unique relative action.
The remaining Levi factor is diagonal when the transporter carries the Borel pair. -/
theorem classify (hg : Carries c d g) :
    ∃ a, Factors c d g a ∧ (Based c d g → DiagFactors c d g a) ∧
      ∀ w, Factors c d g w → w = a := by
  obtain ⟨P, hp⟩ := transversal g
  obtain ⟨hs, hr⟩ := support hg
  have eq (i j) := hs _ _ _ _ (hp i) (hp j)
  obtain ⟨Q, ho, he⟩ := sort _ _ P eq
  have eq' (i j) : cutLabel b c i = cutLabel b c j ↔ cutLabel b d (Q i) = cutLabel b d (Q j) := by
    rw [he, he]; exact eq i j
  have rev : ∀ i, Q i.rev = (Q i).rev := by
    refine ordered_rev (cutLabel_isSelfDual c) (cutLabel_isSelfDual d) ho eq' fun i => ?_
    rw [he, he]; exact hr _ _ _ (hp i) (hp i.rev)
  let a : Signed (size b n) := ⟨Q, fun _ => false⟩
  have rel : (level b c).Relative (level b d) a :=
    relative_of_order (fun _ _ => rfl) rev ho eq'
  obtain ⟨z, hz, _⟩ := lift_of_relative (F := F) (E := E) rel
  have hz' : Along Q z := along_matrix rel.1 hz
  let m := z⁻¹ * g
  have eg : g = z * m := by simp [m]
  have ef : (frame F E b n).read g = matrix .linear E.Carrier a * (frame F E b n).read m := by
    rw [← hz, ← read_mul, ← eg]
  have nz (i j : Index b n)
      (hij : (frame F E b n).read m i j ≠ 0) : (frame F E b n).read g (Q i) j ≠ 0 := by
    rw [eg, hz'.mul_left]
    exact mul_ne_zero ((hz' _ _).mpr rfl) hij
  have hm : m ∈ M F E b c := by
    apply (mem m).mpr
    intro i j hne
    by_contra hn
    exact hne ((hs _ _ _ _ (hp i) (nz i j hn)).mpr (he i).symm)
  refine ⟨a, ⟨allows, rel, m, hm, ef⟩, ?_, ?_⟩
  · intro hb
    have hP := along_of_based hb hp
    have e : Q = P := ordered_unique (ordered_of_based hb hP) ho eq he
    refine ⟨allows, rel, m, hm, ?_, ef⟩
    intro i j hne
    by_contra hn
    exact hne (P.injective ((DFunLike.congr_fun e i).symm.trans ((hP _ _).mp (nz i j hn)).symm))
  · rintro w ⟨_, hw, x, hx, ex⟩
    obtain ⟨v, hv, _⟩ := lift_of_relative (F := F) (E := E) hw
    have hV := along_matrix hw.1 hv
    rw [← hv, ← read_mul] at ex
    have V : w.perm = Q := by
      refine ordered_unique ho (relative_order hw) eq' fun i => ?_
      obtain ⟨j, hj⟩ := P.surjective (w.perm i)
      have hn := hp j
      rw [ex, hj, hV.mul_left] at hn
      have hlabel : cutLabel b c i = cutLabel b c j := by
        by_contra hne
        exact hn (by rw [(mem x).mp hx _ _ hne, mul_zero])
      rw [he, ← hj]
      exact ((eq i j).mp hlabel).symm
    exact Signed.ext V (funext (hw.1 rfl))

theorem weylRange : (frame F E b n).WeylRange (level b c) (level b d)
    (standardParabolic F E b c) (standardParabolic F E b d) := by
  refine ⟨fun g => ⟨?_, ?_⟩, (fun _ _ hr => lift_of_relative (F := F) (E := E) hr),
    fun g => ⟨?_, ?_⟩⟩
  · intro hg
    obtain ⟨a, ha, _, hu⟩ := classify hg
    exact ⟨a, ha, hu⟩
  · rintro ⟨a, ha, _⟩
    exact carries_of_factors ha
  · intro hg
    obtain ⟨a, _, ha, hu⟩ := classify hg.1
    exact ⟨a, ha hg, fun w hw => hu w (DiagFactors.factors hw)⟩
  · rintro ⟨a, ha, _⟩
    exact based_of_factors ha

end Transporter

/-- The right Levi and right torus factorizations for both unitary parities. -/
theorem classification.{u,v} : ClassificationStatement.{u,v} := by
  intro p _ F E _ _ b n c d
  exact Transporter.weylRange

end Langlands.Endoscopy.ClassicalTits.Unitary
