import Langlands.Endoscopy.Real.RealEllipticSpinStatement
import Langlands.Endoscopy.Real.RealEllipticKostantStatement

/-! # Enumerating type D coroots by successive simple reflections -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticSpin

namespace EllipticWord

variable {m : ℕ}

def level : Half m → ℤ
  | some i => m - (i.val : ℤ)
  | none => 0

def height (m : ℕ) : Weight m := ∑ i, level i • axis i

theorem height_coroot (p : Pair m) (b : Bool) : height m (coroot (p,b)) =
    if b then level (some (first p)) + level (second p)
    else level (some (first p)) - level (second p) := by
  cases b <;> simp [height, coroot, LinearMap.sum_apply, axis, Pi.single_apply,
    mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, -Fintype.sum_option]

theorem height_pos (i : Upper m) : 0 < height m (coroot i) := by
  rcases i with ⟨p,b⟩
  rw [height_coroot]
  rcases p with ⟨⟨i,j⟩,h⟩ | i
  · change i < j at h
    cases b <;> simp only [level, first, second, Bool.false_eq_true, ↓reduceIte] <;> omega
  cases b <;> simp only [level, first, second, Bool.false_eq_true,
    ↓reduceIte] <;> omega

theorem not_negative (i j : Upper m) : coroot i ≠ -coroot j := by
  intro h
  have hi := height_pos i
  rw [h, map_neg] at hi
  have hj := height_pos j
  omega

/-- The character paired with this coroot in the simply laced datum. -/
def root : Upper m → Weight m
  | (p,true) => axis (some (first p)) + axis (second p)
  | (p,false) => axis (some (first p)) - axis (second p)

theorem root_coroot (i : Upper m) : root i (coroot i) = 2 := by
  rcases i with ⟨p,b⟩
  cases b <;> simp [root, coroot, axis, distinct p, (distinct p).symm]

def reflectIn (i : Upper m) (v : Y m) := v - root i v • coroot i

theorem reflectIn_twice (i : Upper m) (v : Y m) : reflectIn i (reflectIn i v) = v := by
  simp only [reflectIn, map_sub, map_smul, root_coroot, smul_eq_mul]
  rw [show root i v - root i v * 2 = -root i v by ring, neg_smul, sub_neg_eq_add, sub_add_cancel]

def reflection (i : Upper m) : Y m ≃ₗ[ℤ] Y m where
  toFun := reflectIn i
  invFun := reflectIn i
  left_inv := reflectIn_twice i
  right_inv := reflectIn_twice i
  map_add' := by intro x y; simp only [reflectIn, map_add, add_smul]; abel
  map_smul' := by intro c v; simp only [reflectIn, map_smul, smul_sub, smul_eq_mul, mul_smul, RingHom.id_apply]

theorem reflection_self (i : Upper m) : reflection i (coroot i) = -coroot i := by
  change reflectIn i (coroot i) = _
  rw [reflectIn, root_coroot, show (2 : ℤ) = 1 + 1 by decide, add_smul, one_smul]
  abel

def Simple (i : Upper m) : Prop :=
  ¬ ∃ j k, coroot i = coroot j + coroot k

abbrev Wall (m : ℕ) := {i : Upper m // Simple i}

/-- The property of the simple walls used in the enumeration. -/
def Permutes (m : ℕ) : Prop := ∀ a : Wall m, ∀ i : Upper m, i ≠ a.val →
  ∃ j, reflection a.val (coroot i) = coroot j

end EllipticWord

open EllipticWord

/-- The upper coroots, their simple walls, and the action off each wall. -/
def RealEllipticWordStatement : Prop :=
  ∀ (m : ℕ), Function.Injective (coroot (m := m)) ∧
    (∀ i : Upper m, Simple i ↔ height m (coroot i) = 1) ∧ Permutes m


namespace EllipticWord

variable {m : ℕ}

open Classical in
/-- For a partial product `w`, the roots whose inverse images are still positive. -/
def remaining (w : Y m ≃ₗ[ℤ] Y m) : Finset (Upper m) :=
  Finset.univ.filter fun i => ∃ j, w (coroot j) = coroot i

theorem mem_remaining (w : Y m ≃ₗ[ℤ] Y m) (i : Upper m) :
    i ∈ remaining w ↔ ∃ j, w (coroot j) = coroot i := by simp [remaining]

def Signed (w : Y m ≃ₗ[ℤ] Y m) : Prop :=
  ∀ i, ∃ j, w (coroot i) = coroot j ∨ w (coroot i) = -coroot j

theorem Signed.step {w : Y m ≃ₗ[ℤ] Y m} (hw : Signed w) (hp : Permutes m) (a : Wall m) :
    Signed (w * reflection a.val) := by
  intro i
  change ∃ j, w (reflection a.val (coroot i)) = coroot j ∨
    w (reflection a.val (coroot i)) = -coroot j
  by_cases h : i = a.val
  · obtain ⟨j,hj⟩ := hw a.val
    rw [h, reflection_self, map_neg]
    exact ⟨j, by rcases hj with hj | hj <;> simp [hj]⟩
  obtain ⟨k,hk⟩ := hp a i h
  rw [hk]
  exact hw k

theorem Signed.ascent {w : Y m ≃ₗ[ℤ] Y m} (hw : Signed w) (hs : (remaining w).Nonempty) :
    ∃ a : Wall m, ∃ k, w (coroot a.val) = coroot k := by
  obtain ⟨k,hk⟩ := hs
  obtain ⟨j,hj⟩ := (mem_remaining w k).mp hk
  let s := Finset.univ.filter (fun i => 0 < height m (w (coroot i)))
  have hs' (i) : i ∈ s ↔ 0 < height m (w (coroot i)) := by simp [s]
  have hne : s.Nonempty := ⟨j,(hs' j).mpr (hj.symm ▸ height_pos k)⟩
  obtain ⟨i,hi,hmin⟩ := s.exists_min_image (fun i => height m (coroot i)) hne
  have hpos := (hs' i).mp hi
  have ha : Simple i := by
    rintro ⟨u,v,he⟩
    rw [he,map_add,map_add] at hpos
    have hj' := height_pos u
    have hk' := height_pos v
    rcases lt_or_ge 0 (height m (w (coroot u))) with hu | hu
    · have h := hmin u ((hs' u).mpr hu)
      rw [he,map_add] at h
      omega
    · have h := hmin v ((hs' v).mpr (by omega))
      rw [he,map_add] at h
      omega
  obtain ⟨l,hl | hl⟩ := hw i
  · exact ⟨⟨i,ha⟩,l,hl⟩
  · rw [hl,map_neg] at hpos
    have := height_pos l
    omega

variable {w : Y m ≃ₗ[ℤ] Y m} {a : Wall m} {k : Upper m}

theorem survives (hp : Permutes m) {i : Upper m} (hi : i ≠ a.val) :
    ∃ j, (w * reflection a.val) (coroot j) = w (coroot i) := by
  obtain ⟨j,hj⟩ := hp a i hi
  refine ⟨j,?_⟩
  change w (reflection a.val (coroot j)) = _
  rw [← hj]
  exact congrArg w (reflectIn_twice _ _)

theorem erase (hinj : Function.Injective (coroot (m := m))) (hp : Permutes m)
    (hk : w (coroot a.val) = coroot k) :
    remaining (w * reflection a.val) = (remaining w).erase k := by
  ext i
  rw [mem_remaining, Finset.mem_erase, mem_remaining]
  constructor
  · rintro ⟨j,hj⟩
    change w (reflection a.val (coroot j)) = coroot i at hj
    constructor
    · rintro rfl
      have he := w.injective (hj.trans hk.symm)
      have he' := congrArg (reflection a.val) he
      rw [reflection_self] at he'
      exact not_negative j a.val ((reflectIn_twice a.val (coroot j)).symm.trans he')
    · by_cases he : j = a.val
      · rw [he, reflection_self, map_neg, hk] at hj
        exact (not_negative i k hj.symm).elim
      obtain ⟨l,hl⟩ := hp a j he
      exact ⟨l,by rw [← hl, hj]⟩
  · rintro ⟨hne,j,hj⟩
    have h : j ≠ a.val := by
      rintro rfl
      exact hne (hinj (hj.symm.trans hk))
    rw [← hj]
    exact survives hp h

abbrev Word (m n : ℕ) := Fin n → Wall m

variable {n : ℕ}

def act (b : Word m n) (i : Fin (n+1)) : Y m ≃ₗ[ℤ] Y m :=
  Fin.partialProd (fun j => reflection (b j).val) i

@[simp] theorem act_zero (b : Word m n) : act b 0 = 1 := by simp [act]

theorem act_cons (a : Wall m) (b : Word m n) (i : Fin (n+1)) :
    act (Fin.cons a b) i.succ = reflection a.val * act b i := by
  rw [act, Fin.partialProd_succ', Fin.cons_zero]
  congr 1

theorem enumerate (hinj : Function.Injective (coroot (m := m))) (hp : Permutes m)
    (hw : Signed w) (hn : (remaining w).card = n) :
    ∃ (b : Word m n) (e : Fin n → Upper m),
      (∀ i, (w * act b i.castSucc) (coroot (b i).val) = coroot (e i)) ∧
      (∀ j ∈ remaining w, ∃ i, e i = j) ∧ remaining (w * act b (Fin.last n)) = ∅ := by
  induction n generalizing w with
  | zero =>
    have he := Finset.card_eq_zero.mp hn
    refine ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,?_,?_⟩
    · simp [he]
    · simpa using he
  | succ n ih =>
    obtain ⟨a,k,hk⟩ := hw.ascent (Finset.card_pos.mp (by omega))
    have he := erase hinj hp hk
    have hkm : k ∈ remaining w := (mem_remaining w k).mpr ⟨a.val,hk⟩
    have hcard : (remaining (w * reflection a.val)).card = n := by
      rw [he, Finset.card_erase_of_mem hkm, hn, Nat.add_sub_cancel]
    obtain ⟨b,e,hb,hs,ht⟩ := ih (hw.step hp a) hcard
    refine ⟨Fin.cons a b,Fin.cons k e,?_,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hk
      | succ i =>
        rw [Fin.castSucc_succ, act_cons, ← mul_assoc, Fin.cons_succ, Fin.cons_succ]
        exact hb i
    · intro j hj
      by_cases h : j = k
      · exact ⟨0,by simp [h]⟩
      obtain ⟨i,hi⟩ := hs j (by rw [he]; exact Finset.mem_erase.mpr ⟨h,hj⟩)
      exact ⟨i.succ,by rw [Fin.cons_succ,hi]⟩
    · rw [← Fin.succ_last, act_cons, ← mul_assoc]
      exact ht

theorem initial : remaining (1 : Y m ≃ₗ[ℤ] Y m) = Finset.univ := by
  ext i
  exact iff_of_true ((mem_remaining 1 i).mpr ⟨i,rfl⟩) (Finset.mem_univ i)

/-- A single step discards at most one previously positive root. -/
theorem card_step (hinj : Function.Injective (coroot (m := m))) (hp : Permutes m)
    (w : Y m ≃ₗ[ℤ] Y m) (a : Wall m) :
    (remaining w).card ≤ (remaining (w * reflection a.val)).card + 1 := by
  by_cases h : ∃ i, w (coroot a.val) = coroot i
  · obtain ⟨i,hi⟩ := h
    have hmem := (mem_remaining w i).mpr ⟨a.val,hi⟩
    rw [erase hinj hp hi, Finset.card_erase_of_mem hmem]
    omega
  apply Nat.le_succ_of_le
  apply Finset.card_le_card
  intro i hi
  obtain ⟨j,hj⟩ := (mem_remaining w i).mp hi
  have hne : j ≠ a.val := fun he => h ⟨i,he ▸ hj⟩
  rw [mem_remaining, ← hj]
  exact survives hp hne

theorem lower_bound (h : RealEllipticWordStatement) (b : Word m n)
    (he : remaining (act b (Fin.last n)) = ∅) : Fintype.card (Upper m) ≤ n := by
  obtain ⟨hinj,_,hp⟩ := h m
  have aux (i : Fin (n+1)) : Fintype.card (Upper m) ≤ (remaining (act b i)).card + i.val := by
    induction i using Fin.induction with
    | zero => simp [initial]
    | succ i ih =>
      have hs := card_step hinj hp (act b i.castSucc) (b i)
      rw [show act b i.succ = act b i.castSucc * reflection (b i).val by
        rw [act,Fin.partialProd_succ]; rfl]
      rw [Fin.val_succ]
      rw [Fin.val_castSucc] at ih
      omega
  simpa [he] using aux (Fin.last n)

abbrev count (m : ℕ) := Fintype.card (Upper m)

theorem longest (h : RealEllipticWordStatement) (m : ℕ) :
    ∃ (b : Word m (count m)) (e : Fin (count m) ≃ Upper m),
      (∀ i, act b i.castSucc (coroot (b i).val) = coroot (e i)) ∧
      remaining (act b (Fin.last _)) = ∅ := by
  obtain ⟨hinj,_,hp⟩ := h m
  have hw : Signed (1 : Y m ≃ₗ[ℤ] Y m) := fun i => ⟨i,Or.inl rfl⟩
  obtain ⟨b,e,hb,hs,ht⟩ := enumerate (n := count m) hinj hp hw (by rw [initial]; rfl)
  have he : Function.Bijective e := by
    rw [Fintype.bijective_iff_surjective_and_card]
    exact ⟨fun i => hs i (by rw [initial]; exact Finset.mem_univ _), Fintype.card_fin _⟩
  exact ⟨b, Equiv.ofBijective e he, by simpa using hb, by simpa using ht⟩

theorem negative (h : RealEllipticWordStatement) (b : Word m n)
    (he : remaining (act b (Fin.last n)) = ∅) (i : Upper m) :
    ∃ j, act b (Fin.last n) (coroot i) = -coroot j := by
  have hs (k : Fin (n+1)) : Signed (act b k) := by
    induction k using Fin.induction with
    | zero => rw [act_zero]; exact fun i => ⟨i,Or.inl rfl⟩
    | succ k ih =>
      rw [act, Fin.partialProd_succ]
      exact ih.step (h m).2.2 (b k)
  obtain ⟨j,hj | hj⟩ := hs (Fin.last n) i
  · have hmem := (mem_remaining _ j).mpr ⟨i,hj⟩
    rw [he] at hmem
    exact (Finset.notMem_empty _ hmem).elim
  exact ⟨j,hj⟩

open EllipticSplitting EllipticKostant

def pairing (v : Y m) : X m →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (x.toAdd v)
  map_one' := rfl
  map_mul' _ _ := rfl

universe u v
variable {G : Type u} [Group G] {ι : Point (X m) →* G} {φ : Wall m → SL →* G}

/-- The torus identities for each simple rank one homomorphism. -/
structure OnTorus (ι : Point (X m) →* G) (φ : Wall m → SL →* G) : Prop where
  diagonal_eq (a : Wall m) (z : ℂˣ) : φ a (diagonal z) = ι (evaluate (exponent a.val) z)
  conjugate (a : Wall m) (v : Y m) (z : ℂˣ) : φ a lift * ι (evaluate (pairing v) z) =
    ι (evaluate (pairing (reflection a.val v)) z) * φ a lift

theorem OnTorus.transport (t : OnTorus ι φ) (b : Word m n) (i : Fin (n+1))
    (v : Y m) (z : ℂˣ) :
    representative (φ ∘ b) i * ι (evaluate (pairing v) z) =
      ι (evaluate (pairing (act b i v)) z) * representative (φ ∘ b) i := by
  induction i using Fin.induction generalizing v with
  | zero => simp [representative]
  | succ i ih =>
    rw [representative, Fin.partialProd_succ, mul_assoc, Function.comp_apply, t.conjugate,
      ← mul_assoc, act, Fin.partialProd_succ]
    exact (congrArg (· * φ (b i) lift) (ih (reflection (b i).val v))).trans (mul_assoc _ _ _)

theorem OnTorus.coroots (t : OnTorus ι φ) (b : Word m n) (e : Fin n ≃ Upper m)
    (he : ∀ i, act b i.castSucc (coroot (b i).val) = coroot (e i)) :
    Coroots ι (φ ∘ b) (exponent ∘ e) := by
  intro i z
  rw [Function.comp_apply, t.diagonal_eq]
  have hh := t.transport b i.castSucc (coroot (b i).val) z
  rw [he] at hh
  exact hh

theorem correction_order (e : Fin n ≃ Upper m) (a : Upper m → ℂˣ) :
    correction (exponent ∘ e) (a ∘ e) = correction exponent a := by
  apply MonoidHom.ext
  intro x
  rw [correction_apply, correction_apply]
  exact Equiv.prod_comp e fun i => a i ^ (exponent i x).toAdd

/-- With the pinning, section, real structure and diagonalizer as in the
Kostant calculation, the upper-chamber constant a-data give the trivial class. -/
theorem twisted [NeZero m] {L : Type v} [MulAction G L] {U V : Subgroup G}
    {H : Fin (n+1) → L} {Z : L} {S : MulAut G} {τ : L → L}
    (hk : RealEllipticKostantStatement.{u,v,0})
    (t : OnTorus ι φ) (b : Word m n) (e : Fin n ≃ Upper m)
    (he : ∀ i, act b i.castSucc (coroot (b i).val) = coroot (e i))
    {k : Fin m → ℝ} (ha : StrictAnti k) (hp : ∀ i, 0 < k i) {c : Fin n → ℂˣ}
    (d : Coordinates U V (φ ∘ b) H Z (data ha hp ∘ e) c)
    (hr : Rational ι U V H Z S τ) (hg : ∃ g : G, Normalized U V g ∧ g • H 0 = Z)
    (q h : G) (hreal : S q = q) (hz : h • H 0 = q • Z)
    (hσ : ∀ u, S (h * ι u * h⁻¹) = h * ι (sigma u) * h⁻¹)
    (hi : Function.Injective ι) (A : MulAut G)
    (hθ : ∀ u, A (ι u) = ι (u.comp (diagram m).toMonoidHom)) (hc : Function.Commute A S)
    (hh : A h = h) (hn : A (representative (φ ∘ b) (Fin.last n)) = representative (φ ∘ b) (Fin.last n))
    (hpos : ∀ i, ∃ r : ℝ, 0 < r ∧ (c i : ℂ) = r) :
    ∃ u : cycles (diagram m), transported ι S h (representative (φ ∘ b) (Fin.last n))
      (correction exponent (fun _ => phase)) = ι u.val ∧ classOf (diagram m) u = 1 := by
  rw [← correction_order e]
  refine EllipticKostant.twisted hk d (t.coroots b e he) hr hg q h hreal hz hσ hi
    (diagram m) A hθ hc hh hn ((e.trans (swapLast m)).trans e.symm) ?_ _ (fun _ => rfl) hpos ?_
  · intro i x
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply, exponent_diagram]
  · intro i
    exact ⟨value k (e i), value_pos ha hp (e i), rfl⟩

end EllipticWord

end Langlands.Endoscopy.Real
