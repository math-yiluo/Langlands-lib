import Langlands.Stabilization.Descent.DescentNumbering
import Langlands.Stabilization.Descent.NonstandardDiagramWeightsProof
import Langlands.LinearAlgebra.FiniteCartanClassification
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix

/-! # Simultaneous numbering from a nonconstant scale profile -/

set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Endoscopy.Nonstandard Nonstandard Nonstandard.Bound
open Langlands.LinearAlgebra FiniteCartanMatrix

namespace DescentGeometry

section Component

open Matrix
open scoped Classical

/-- The transpose is symmetrized on the left by the squared root lengths. -/
private theorem finiteTranspose {J X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Finite J] [DecidableEq J] {Q : RootDatum J X Y} (b : Q.Base) :
    (Matrix.of fun i j : b.support => Q.pairing j i).IsFiniteCartan := by
  have hM : (Matrix.of fun i j : b.support => Q.pairing j i) = b.cartanMatrixᵀ := by
    ext i j
    simpa using (b.algebraMap_cartanMatrixIn_apply ℤ j i).symm
  rw [hM]
  let := Fintype.ofFinite J
  let P := Q.posRootForm ℤ
  let d := fun i : b.support => P.rootLength i
  refine ⟨b.cartanMatrix_apply_same, fun i j hij => b.cartanMatrix_le_zero_of_ne j i hij.symm,
    fun _ _ => b.cartanMatrix_apply_eq_zero_iff_symm, d, fun i => P.rootLength_pos i, ?_⟩
  rw [← PosDef.transpose_iff, transpose_mul, diagonal_transpose, transpose_transpose]
  have he : b.cartanMatrix * diagonal d = (2 : ℤ) • P.posForm.toMatrix b.toWeightBasisInt := by
    ext i j
    simp only [mul_diagonal, Matrix.smul_apply, LinearMap.BilinForm.toMatrix_apply,
      Int.zsmul_eq_mul, d]
    apply FaithfulSMul.algebraMap_injective ℤ ℤ
    simp only [map_mul, RootPairing.RootPositiveForm.algebraMap_rootLength,
      RootPairing.Base.algebraMap_cartanMatrixIn_apply, RootPairing.Base.coe_toWeightBasisInt_apply,
      RootPairing.RootPositiveForm.algebraMap_posForm, map_ofNat]
    exact (P.two_mul_apply_root_root i j).symm
  rw [he]
  apply Matrix.PosDef.smul _ two_pos
  have hs : P.posForm.IsSymm := by
    simpa only [LinearMap.BilinForm.isSymm_iff] using P.isSymm_posForm
  rw [← LinearMap.BilinForm.posDef_toQuadraticMap_iff_matrix _ _ hs]
  simpa only [P, RootPairing.posRootForm_eq] using Q.posRootForm_rootFormIn_posDef ℤ

variable {F : Type} [Field F] {B : Pinned F} {i : Vertex B}

/-- A function on a component is constant if it agrees across each nonzero pairing. -/
private theorem componentConst {α : Sort*} (f : ↥(component i) → α)
    (step : ∀ x y, B.datum.datum.pairing y.val.val x.val.val ≠ 0 → f x = f y)
    (x y : component i) : f x = f y := by
  have aux (u v : Vertex B) (h : Relation.EqvGen (fun r s : Vertex B =>
      B.datum.datum.pairing r.val s.val ≠ 0) u v) (hu : u ∈ component i) (hv : v ∈ component i) :
      f ⟨u, hu⟩ = f ⟨v, hv⟩ := by
    induction h with
    | rel _ _ h => exact (step _ _ h).symm
    | refl => rfl
    | symm _ _ _ ih => exact (ih hv hu).symm
    | trans _ _ _ h _ ih jk =>
      have hm := Relation.EqvGen.trans _ _ _ hu h
      exact (ih hu hm).trans (jk hm hv)
  exact aux x y (.trans _ _ _ (.symm _ _ x.property) y.property) x.property y.property

private theorem classifyComponent (i : Vertex B) :
    HasIrreducibleCartanType (Matrix.of fun x y : component i =>
      B.datum.datum.pairing y.val.val x.val.val) := by
  let : Nonempty ↥(component i) := ⟨⟨i, Relation.EqvGen.refl _⟩⟩
  let M := Matrix.of fun x y : component i => B.datum.datum.pairing y.val.val x.val.val
  have hM : M.IsFiniteCartan := by
    exact finiteCartan_submatrix (finiteTranspose B.datum.base)
      (Subtype.val_injective (p := fun x => x ∈ component i))
  apply finiteCartanClassification _ M hM
  apply (isIndecomposable_iff_blockTriangular_const (α := ℕ) M).mpr
  intro f hf
  refine ⟨f (Classical.arbitrary _), funext fun x => componentConst f ?_ x _⟩
  intro u v h
  exact le_antisymm (le_of_not_gt fun lt => h (hf lt))
    (le_of_not_gt fun lt => h ((hM.zero_comm u v).mpr (hf lt)))

end Component

variable {F : Type} [Field F] {G B : Pinned F} {T : Triple G B} {i : Vertex B}
  {n N m : ℕ} {r : ℤ} {a : ℚ}

/-- In the direction from the smaller to the larger scale, the transposed
second entry is an integral multiple of the ratio. -/
private theorem ratio_dvd (ha : 0 < a) (x y : component i)
    (hx : scales T i x = a) (hy : scales T i y = r * a) :
    r ∣ B.datum.datum.pairing y.val.val x.val.val := by
  refine ⟨G.datum.datum.pairing (T.τ y.val.val) (T.τ x.val.val), ?_⟩
  have h := Bound.pairing T y.val.val x.val.val
  unfold scales at hx hy
  rw [hx, hy, mul_comm (r : ℚ), mul_assoc] at h
  exact_mod_cast mul_left_cancel₀ ha.ne' h.symm

private theorem not_dvd_unit (hr : r = 2 ∨ r = 3) : ¬ r ∣ -1 := by
  rcases hr with rfl | rfl <;> decide

private theorem crossing (ha : 0 < a) (hr : r = 2 ∨ r = 3)
    (hmin : ∃ x, scales T i x = a) (hb : ∀ x, scales T i x = a ∨ scales T i x = r * a)
    (hc : Nat.card {x // scales T i x = r * a} = m) (hm : 0 < m) :
    ∃ x y : component i, scales T i x = a ∧ scales T i y = r * a ∧
      B.datum.datum.pairing y.val.val x.val.val ≠ 0 := by
  obtain ⟨u, hu⟩ := hmin
  obtain ⟨⟨v, hv⟩⟩ := (Nat.card_pos_iff.mp (hc.symm ▸ hm :
    0 < Nat.card {x // scales T i x = r * a})).1
  have hne : a ≠ (r : ℚ) * a := by rcases hr with rfl | rfl <;> norm_num <;> linarith
  by_contra! h
  apply hne
  refine hu.symm.trans ((componentConst (scales T i) ?_ u v).trans hv)
  intro x y hxy
  rcases hb x with hx | hx <;> rcases hb y with hy | hy
  · exact hx.trans hy.symm
  · exact (hxy (h x y hx hy)).elim
  · exact (hxy (B.datum.datum.pairing_eq_zero_iff.mpr (h y x hy hx))).elim
  · exact hx.trans hy.symm

private theorem excludeSimplyLaced {M : Matrix (Fin n) (Fin n) ℤ}
    (ha : 0 < a) (hr : r = 2 ∨ r = 3)
    (cross : ∃ x y : component i, scales T i x = a ∧ scales T i y = r * a ∧
      B.datum.datum.pairing y.val.val x.val.val ≠ 0)
    (h : HasCartanMatrix (Matrix.of fun x y : component i =>
      B.datum.datum.pairing y.val.val x.val.val) M) (hs : M.IsSimplyLaced) : False := by
  obtain ⟨x, y, hx, hy, hne⟩ := cross
  have hxy : x ≠ y := by
    rintro rfl
    rcases hr with rfl | rfl <;> norm_num at hy <;> linarith
  obtain ⟨e, he⟩ := h
  have hd := ratio_dvd ha x y hx hy
  simp only [Matrix.of_apply] at he
  rw [he] at hd hne
  exact not_dvd_unit hr ((hs (e.injective.ne hxy)).resolve_left hne ▸ hd)

/-- The specified pair `p,q` is the only multiple edge, directed towards
`q` in the transposed matrix. The predicate `P` marks the high side. -/
private theorem recognize {M : Matrix (Fin n) (Fin n) ℤ}
    (ha : 0 < a) (hr : r = 2 ∨ r = 3) (hN : Nat.card ↥(component i) = N)
    (hb : ∀ x, scales T i x = a ∨ scales T i x = r * a)
    (hc : Nat.card {x // scales T i x = r * a} = m)
    (cross : ∃ x y : component i, scales T i x = a ∧ scales T i y = r * a ∧
      B.datum.datum.pairing y.val.val x.val.val ≠ 0)
    (h : HasCartanMatrix (Matrix.of fun x y : component i =>
      B.datum.datum.pairing y.val.val x.val.val) M)
    (s : ℤ) (hs : s = 2 ∨ s = 3) (P : Fin n → Prop) [DecidablePred P] (p q : Fin n)
    (hpq : M p q = -s ∧ M q p = -1 ∧ ¬P p ∧ P q)
    (shape : ∀ x y, x ≠ y → M x y ≠ 0 →
      (M x y = -1 ∧ M y x = -1 ∧ (P x ↔ P y)) ∨ (x = p ∧ y = q) ∨ (x = q ∧ y = p)) :
    r = s ∧ N = n ∧ m = Nat.card {x // P x} ∧
      HasNumbering T i M (fun x => if P x then s * a else a) := by
  obtain ⟨e, he⟩ := h
  simp only [Matrix.of_apply] at he
  obtain ⟨u, v, hu, hv, huv⟩ := cross
  have hne : a ≠ (r : ℚ) * a := by rcases hr with rfl | rfl <;> norm_num <;> linarith
  have hd := ratio_dvd ha u v hu hv
  rw [he] at hd huv
  have hdiff : u ≠ v := fun h => hne (hu.symm.trans (h ▸ hv))
  obtain ⟨hup, hvq⟩ : e u = p ∧ e v = q := by
    rcases shape _ _ (e.injective.ne hdiff) huv with ⟨h1, _⟩ | h | ⟨h1, h2⟩
    · rw [h1] at hd
      exact (not_dvd_unit hr hd).elim
    · exact h
    · rw [h1, h2, hpq.2.1] at hd
      exact (not_dvd_unit hr hd).elim
  rw [hup, hvq, hpq.1] at hd
  have hrs : r = s := by
    rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;> omega
  subst s
  let good := fun x => (scales T i x = r * a ↔ P (e x))
  have gu : good u := by simp [good, hu, hne, hup, hpq.2.2.1]
  have gv : good v := by simp [good, hv, hvq, hpq.2.2.2]
  have simple (x y : component i) (h1 : M (e x) (e y) = -1) :
      scales T i x = a → scales T i y ≠ r * a := by
    intro hx hy
    have hdiv := ratio_dvd ha x y hx hy
    rw [he, h1] at hdiv
    exact not_dvd_unit hr hdiv
  have edge (x y : component i) (hxy : B.datum.datum.pairing y.val.val x.val.val ≠ 0) :
      good x = good y ∧ scales T i x * (M (e x) (e y) : ℚ) =
        scales T i y * (M (e y) (e x) : ℚ) := by
    by_cases h' : x = y
    · subst y; exact ⟨rfl, rfl⟩
    rw [he] at hxy
    rcases shape _ _ (e.injective.ne h') hxy with ⟨h1, h2, hP⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have heq : scales T i x = scales T i y := by
        rcases hb x with hx | hx <;> rcases hb y with hy | hy
        · exact hx.trans hy.symm
        · exact (simple x y h1 hx hy).elim
        · exact (simple y x h2 hy hx).elim
        · exact hx.trans hy.symm
      simp only [good, heq, hP, h1, h2, and_self]
    · rw [e.injective (hx.trans hup.symm), e.injective (hy.trans hvq.symm)]
      refine ⟨propext (iff_of_true gu gv), ?_⟩
      rw [hu, hv, hup, hvq, hpq.1, hpq.2.1]; push_cast; ring
    · rw [e.injective (hx.trans hvq.symm), e.injective (hy.trans hup.symm)]
      refine ⟨propext (iff_of_true gv gu), ?_⟩
      rw [hu, hv, hup, hvq, hpq.1, hpq.2.1]; push_cast; ring
  have allGood (x) : scales T i x = r * a ↔ P (e x) :=
    (componentConst good (fun x y hxy => (edge x y hxy).1) u x).mp gu
  have first (x y : component i) : G.datum.datum.pairing (T.τ x.val.val) (T.τ y.val.val) =
      M (e x) (e y) := by
    have hpos : 0 < scales T i x := (T.roots x.val.val).1
    apply Int.cast_injective (α := ℚ)
    apply mul_left_cancel₀ hpos.ne'
    change T.b x.val.val * _ = _
    rw [Bound.pairing T, he y x]
    by_cases hxy : B.datum.datum.pairing y.val.val x.val.val = 0
    · have hyx := B.datum.datum.pairing_eq_zero_iff.mp hxy
      rw [← he, ← he, hxy, hyx]; simp
    · exact (edge x y hxy).2.symm
  refine ⟨rfl, hN.symm.trans ((Nat.card_congr e).trans (Nat.card_fin _)),
    hc.symm.trans (Nat.card_congr (e.subtypeEquiv allGood)), e.symm, ?_, ?_, ?_⟩
  · intro x y; rw [first, e.apply_symm_apply, e.apply_symm_apply]
  · intro x y; rw [he, e.apply_symm_apply, e.apply_symm_apply]
  · intro x
    have hx := allGood (e.symm x)
    rw [e.apply_symm_apply] at hx
    dsimp only
    split
    · exact hx.mpr ‹P x›
    · exact (hb _).resolve_right (mt hx.mp ‹¬P x›)

private theorem lastCard (hn : 2 ≤ n) :
    Fintype.card {x : Fin n // x.val + 1 = n} = 1 := by
  rw [← Nat.card_eq_fintype_card]
  let : Nonempty {x : Fin n // x.val + 1 = n} := ⟨⟨⟨n - 1, by omega⟩, by simp; omega⟩⟩
  have : Subsingleton {x : Fin n // x.val + 1 = n} := by
    constructor
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    exact Subtype.ext (Fin.ext (by dsimp; omega))
  exact Nat.card_unique

private theorem shapeB (hn : 2 ≤ n) (x y : Fin n) (hxy : x ≠ y)
    (h : CartanMatrix.B n x y ≠ 0) :
    (CartanMatrix.B n x y = -1 ∧ CartanMatrix.B n y x = -1 ∧
      (x.val + 1 = n ↔ y.val + 1 = n)) ∨
    (x = ⟨n - 2, by omega⟩ ∧ y = ⟨n - 1, by omega⟩) ∨
    (x = ⟨n - 1, by omega⟩ ∧ y = ⟨n - 2, by omega⟩) := by
  simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff] at h ⊢
  split_ifs at * <;> omega

private theorem numberTwo (hr : r = 2 ∨ r = 3) (hm : 0 < m)
    (ht : TwoScales (scales T i) N m r) :
    ∃ a : ℚ, 0 < a ∧ (
      (r = 2 ∧ m = 1 ∧ HasNumbering T i (CartanMatrix.B N)
        (fun x => if x.val + 1 = N then 2 * a else a)) ∨
      (r = 2 ∧ m = N - 1 ∧ HasNumbering T i (CartanMatrix.C N)
        (fun x => if x.val + 1 = N then a else 2 * a)) ∨
      (r = 2 ∧ N = 4 ∧ m = 2 ∧ HasNumbering T i CartanMatrix.F₄
        (fun x => if x.val < 2 then a else 2 * a)) ∨
      (r = 3 ∧ N = 2 ∧ m = 1 ∧ HasNumbering T i CartanMatrix.G₂
        (fun x => if x.val = 0 then a else 3 * a))) := by
  obtain ⟨hN, a, ha, hmin, hb, hc⟩ := ht
  have cross := crossing ha hr hmin hb hc hm
  refine ⟨a, ha, ?_⟩
  rcases classifyComponent i with ⟨n, _, h⟩ | ⟨n, hn, h⟩ | ⟨n, hn, h⟩ | ⟨n, _, h⟩ | h | h | h | h | h
  · exact (excludeSimplyLaced ha hr cross h (CartanMatrix.isSimplyLaced_A _)).elim
  · obtain ⟨hr', rfl, hm', he⟩ := recognize ha hr hN hb hc cross h 2 (.inl rfl)
      (fun x => x.val + 1 = n) ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
      (by simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff]; split_ifs <;> omega)
      (shapeB hn)
    left
    rw [Nat.card_eq_fintype_card, lastCard hn] at hm'
    exact ⟨hr', hm', by simpa only [Int.cast_ofNat] using he⟩
  · have heq (x y : Fin n) : CartanMatrix.C n x y = CartanMatrix.B n y x := by
      rw [← CartanMatrix.B_transpose]; rfl
    obtain ⟨hr', rfl, hm', he⟩ := recognize ha hr hN hb hc cross h 2 (.inl rfl)
      (fun x => ¬x.val + 1 = n) ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩
      (by simp only [CartanMatrix.C, Matrix.of_apply, Fin.ext_iff]; split_ifs <;> omega)
      (by
        intro x y hxy hne
        rw [heq] at hne
        rw [heq, heq]
        rcases shapeB hn y x hxy.symm hne with ⟨h1, h2, h3⟩ | h | h
        · exact .inl ⟨h1, h2, not_congr h3.symm⟩
        · exact .inr (.inl h.symm)
        · exact .inr (.inr h.symm))
    right; left
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin, lastCard hn] at hm'
    exact ⟨hr', hm', by simpa only [ite_not, Int.cast_ofNat] using he⟩
  · exact (excludeSimplyLaced ha hr cross h (CartanMatrix.isSimplyLaced_D _)).elim
  · exact (excludeSimplyLaced ha hr cross h (CartanMatrix.isSimplyLaced_E _)).elim
  · exact (excludeSimplyLaced ha hr cross h (CartanMatrix.isSimplyLaced_E _)).elim
  · exact (excludeSimplyLaced ha hr cross h (CartanMatrix.isSimplyLaced_E _)).elim
  · obtain ⟨hr', hn', hm', he⟩ := recognize ha hr hN hb hc cross h 2 (.inl rfl)
      (fun x => ¬x.val < 2) 1 2 (by decide) (by intro x y; fin_cases x <;> fin_cases y <;> decide)
    right; right; left
    rw [Nat.card_eq_fintype_card] at hm'
    exact ⟨hr', hn', hm'.trans (by decide), by simpa only [ite_not, Int.cast_ofNat] using he⟩
  · obtain ⟨hr', hn', hm', he⟩ := recognize ha hr hN hb hc cross h 3 (.inr rfl)
      (fun x => ¬x.val = 0) 0 1 (by decide) (by intro x y; fin_cases x <;> fin_cases y <;> decide)
    right; right; right
    rw [Nat.card_eq_fintype_card] at hm'
    exact ⟨hr', hn', hm'.trans (by decide), by simpa only [ite_not, Int.cast_ofNat] using he⟩

/-- In rank two, reversing both lists interchanges the two classical names. -/
private theorem rankTwo :
    HasNumbering T i (CartanMatrix.B 2) (fun x => if x.val + 1 = 2 then 2 * a else a) ↔
    HasNumbering T i (CartanMatrix.C 2) (fun x => if x.val + 1 = 2 then a else 2 * a) := by
  constructor <;> rintro ⟨e, h₁, h₂, hb⟩ <;> refine ⟨Fin.revPerm.trans e, ?_, ?_, ?_⟩
  · intro x y
    rw [Equiv.trans_apply, Equiv.trans_apply, h₁]
    fin_cases x <;> fin_cases y <;> decide
  · intro x y
    rw [Equiv.trans_apply, Equiv.trans_apply, h₂]
    fin_cases x <;> fin_cases y <;> decide
  · intro x; rw [Equiv.trans_apply, hb]; fin_cases x <;> rfl
  · intro x y
    rw [Equiv.trans_apply, Equiv.trans_apply, h₁]
    fin_cases x <;> fin_cases y <;> decide
  · intro x y
    rw [Equiv.trans_apply, Equiv.trans_apply, h₂]
    fin_cases x <;> fin_cases y <;> decide
  · intro x; rw [Equiv.trans_apply, hb]; fin_cases x <;> rfl

end DescentGeometry

open DescentGeometry

/-- Recover the ordered pair of Cartan matrices and all scales on the chosen component. -/
theorem descentNumbering : DescentNumberingStatement := by
  intro F _ G B T i k hp hpos
  cases k with
  | identity => exact (Nat.lt_irrefl 0 hpos).elim
  | BC n =>
    obtain ⟨hn, ht⟩ := hp
    obtain ⟨a, ha, h⟩ := numberTwo (T := T) (i := i) (N := n) (m := 1) (r := 2)
      (.inl rfl) (by decide) (by simpa only [Int.cast_ofNat] using ht)
    refine ⟨a, ha, hn, ?_⟩
    rcases h with ⟨_, _, h⟩ | ⟨_, hm, h⟩ | ⟨_, _, hm, _⟩ | ⟨hr, _⟩
    · exact h
    · have : n = 2 := by omega
      subst n
      exact rankTwo.mpr h
    · omega
    · omega
  | CB n =>
    obtain ⟨hn, ht⟩ := hp
    obtain ⟨a, ha, h⟩ := numberTwo (T := T) (i := i) (N := n) (m := n - 1) (r := 2)
      (.inl rfl) (by omega) (by simpa only [Int.cast_ofNat] using ht)
    refine ⟨a, ha, hn, ?_⟩
    rcases h with ⟨_, hm, h⟩ | ⟨_, _, h⟩ | ⟨_, hN, hm, _⟩ | ⟨hr, _⟩
    · have : n = 2 := by omega
      subst n
      exact rankTwo.mp h
    · exact h
    · omega
    · omega
  | F4 =>
    obtain ⟨a, ha, h⟩ := numberTwo (T := T) (i := i) (N := 4) (m := 2) (r := 2)
      (.inl rfl) (by decide) (by simpa only [Profile, Int.cast_ofNat] using hp)
    refine ⟨a, ha, ?_⟩
    rcases h with ⟨_, hm, _⟩ | ⟨_, hm, _⟩ | ⟨_, _, _, h⟩ | ⟨hr, _⟩
    · omega
    · omega
    · exact h
    · omega
  | G2 =>
    obtain ⟨a, ha, h⟩ := numberTwo (T := T) (i := i) (N := 2) (m := 1) (r := 3)
      (.inr rfl) (by decide) (by simpa only [Profile, Int.cast_ofNat] using hp)
    refine ⟨a, ha, ?_⟩
    rcases h with ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨_, _, _, h⟩
    · omega
    · omega
    · omega
    · exact h

end Langlands.Stabilization.Descent
