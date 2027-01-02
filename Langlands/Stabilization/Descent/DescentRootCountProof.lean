import Langlands.Stabilization.Descent.DescentRootCount
import Mathlib.GroupTheory.Perm.Sign

/-! # Counting signed roots using their pairings with the numbered coroots -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Endoscopy.Nonstandard Nonstandard Nonstandard.Bound DescentGeometry
open Langlands.Ngo.Nonstandard

namespace DescentRootCount

/-- Reducedness forces the multiplier on a positive rational ray to be unique. -/
private lemma scale_eq (D : BasedDatum) (i j : D.I) {a b : ℚ} (ha : 0 < a) (hb : 0 < b)
    (he : a • ratMap D.X (D.datum.root i) = b • ratMap D.X (D.datum.root j)) : a = b := by
  have hi : Function.Injective (ratMap D.X) := Module.Flat.tensorProduct_mk_injective ℤ D.X ℚ
  have hn : ratMap D.X (D.datum.root j) ≠ 0 := by
    rw [← map_zero (ratMap D.X)]
    exact hi.ne (D.datum.ne_zero j)
  let q := a⁻¹ * b
  have h : ratMap D.X (D.datum.root i) = q • ratMap D.X (D.datum.root j) := by
    rw [show q = a⁻¹ * b from rfl, ← smul_smul, ← he, inv_smul_smul₀ ha.ne']
  have dep : ¬ LinearIndependent ℤ ![D.datum.root i, D.datum.root j] := by
    intro hl
    have rel : (q.den : ℤ) • D.datum.root i + (-q.num) • D.datum.root j = 0 := by
      apply hi
      rw [map_add, map_smul, map_smul, map_zero, h, neg_smul, natCast_zsmul,
        ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Rat.den_mul_eq_num,
        Int.cast_smul_eq_zsmul, add_neg_cancel]
    exact (Int.ofNat_ne_zero.mpr q.den_nz) ((LinearIndependent.pair_iff.mp hl _ _ rel).1)
  rcases RootPairing.IsReduced.eq_or_eq_neg (P := D.datum) i j dep with hs | hs
  · rw [hs] at he
    exact smul_left_injective ℚ hn he
  · rw [hs, map_neg, smul_neg, ← neg_smul] at he
    exact ((neg_neg_of_pos ha |>.trans hb).ne (smul_left_injective ℚ hn he)).elim

variable {F : Type} [Field F] {G B : Pinned F} {T : Triple G B} {i : Vertex B}

/-- Pull back the reflected root in two ways, and compare the positive multipliers. -/
theorem scale_reflection (T : Triple G B) (s r : B.datum.I) :
    T.b (B.datum.datum.reflectionPerm s r) = T.b r := by
  have hl : MatchesRootLine T.j (T.τ s) s := by
    unfold MatchesRootLine
    rw [(T.roots s).2, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (T.roots s).1.ne')]
  have he := reflectionComparison T.j _ _ hl (ratMap B.datum.X (B.datum.datum.root r))
  rw [(T.roots r).2, map_smul] at he
  change T.b r • ratMap G.datum.X (G.datum.datum.reflection (T.τ s)
    (G.datum.datum.root (T.τ r))) = T.j.pull (ratMap B.datum.X
      (B.datum.datum.reflection s (B.datum.datum.root r))) at he
  rw [← RootPairing.root_reflectionPerm, ← RootPairing.root_reflectionPerm, (T.roots _).2] at he
  exact scale_eq G.datum _ _ (T.roots _).1 (T.roots _).1 he.symm

variable {n : ℕ} {e : Fin n ≃ ↥(component i)} {x : ℚ} {p : Fin n → ℤ}

/-- The pairing vector comes from a signed root in the indicated count. -/
private def Occurs (T : Triple G B) (e : Fin n ≃ ↥(component i)) (x : ℚ) (p : Fin n → ℤ) : Prop :=
  ∃ r : B.datum.I, (∃ b ∈ component i, B.datum.datum.pairing r b.val ≠ 0) ∧ T.b r = x ∧
    ∀ j, B.datum.datum.pairing r (e j).val.val = p j

private lemma count {J : Type} (v : J → Fin n → ℤ) (hv : Function.Injective v)
    (h : ∀ j, Occurs T e x (v j)) : Nat.card J ≤ rootCount T i x := by
  choose r hr hb hp using h
  let f : J → {r : B.datum.I //
      (∃ b ∈ component i, B.datum.datum.pairing r b.val ≠ 0) ∧ T.b r = x} :=
    fun j => ⟨r j, hr j, hb j⟩
  apply Nat.card_le_card_of_injective f
  intro a b h
  have he : r a = r b := congrArg Subtype.val h
  exact hv (funext fun j => by rw [← hp, ← hp, he])

private lemma Occurs.neg (h : Occurs T e x p) : Occurs T e x (-p) := by
  obtain ⟨r, ⟨b, hb, hn⟩, hx, hp⟩ := h
  refine ⟨B.datum.datum.reflectionPerm r r, ⟨b, hb, ?_⟩,
    (scale_reflection T r r).trans hx, fun j => ?_⟩
  · simpa using hn
  · simp [hp]

variable {M : Matrix (Fin n) (Fin n) ℤ}

/-- The second Cartan matrix is the transpose, so simple roots give columns of `M`. -/
private def col (M : Matrix (Fin n) (Fin n) ℤ) (s : Fin n) := fun j => M j s

private lemma simple (hm : ∀ s j, B.datum.datum.pairing (e s).val.val (e j).val.val = M j s)
    (s : Fin n) (hx : scales T i (e s) = x) : Occurs T e x (col M s) :=
  ⟨_, ⟨(e s).val, (e s).property, by simp⟩, hx, hm s⟩

private lemma Occurs.reflect (h : Occurs T e x p)
    (hm : ∀ s j, B.datum.datum.pairing (e s).val.val (e j).val.val = M j s) (s : Fin n) :
    Occurs T e x (p - p s • col M s) := by
  obtain ⟨r, ⟨b, hb, hn⟩, hx, hp⟩ := h
  let t := (e s).val.val
  let Q := B.datum.datum
  have refl (j : B.datum.I) : Q.pairing (Q.reflectionPerm t r) j =
      Q.pairing r j - Q.pairing r t * Q.pairing t j := by
    change Q.coroot' j (Q.root _) = _
    rw [Q.root_reflectionPerm, Q.reflection_apply_root, map_sub, map_smul, smul_eq_mul]
    rfl
  refine ⟨Q.reflectionPerm t r, ?_, (scale_reflection T t r).trans hx, fun j => ?_⟩
  · by_cases hz : Q.pairing r t = 0
    · refine ⟨b, hb, ?_⟩
      rw [refl, hz, zero_mul, sub_zero]
      exact hn
    · refine ⟨(e s).val, (e s).property, ?_⟩
      change Q.pairing _ t ≠ 0
      rw [refl, Q.pairing_same]
      omega
  · rw [refl]
    simp only [Q, t, hp, hm, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, col]

/-! ## The two classical orientations -/

section ClassicalTypes

variable {N : ℕ}

private def eps (a : Fin N) : Fin N → ℤ := Pi.single a 1

/-- Evaluation on the chain of simple coroots, with terminal coroot `c` times the last axis. -/
private def labels (c : ℤ) : (Fin (n + 1) → ℤ) →ₗ[ℤ] (Fin (n + 1) → ℤ) where
  toFun u := Fin.snoc (fun j : Fin n => u j.castSucc - u j.succ) (c * u (Fin.last n))
  map_add' u v := by
    funext j
    cases j using Fin.lastCases <;> simp <;> ring
  map_smul' k u := by
    funext j
    cases j using Fin.lastCases <;> simp <;> ring

private lemma labels_chain (c : ℤ) (u : Fin (n + 1) → ℤ) (j : Fin n) :
    labels c u j.castSucc = u j.castSucc - u j.succ := by simp [labels]

private lemma labels_last (c : ℤ) (u : Fin (n + 1) → ℤ) :
    labels c u (Fin.last n) = c * u (Fin.last n) := by simp [labels]

private lemma labels_inj {c : ℤ} (hc : c ≠ 0) : Function.Injective (labels (n := n) c) := by
  intro u v h
  funext j
  induction j using Fin.reverseInduction with
  | last =>
    have e := congrFun h (Fin.last n)
    rw [labels_last, labels_last] at e
    exact mul_left_cancel₀ hc e
  | cast j ih =>
    have e := congrFun h j.castSucc
    rw [labels_chain, labels_chain, ih] at e
    exact sub_left_inj.mp e

private lemma swap_eq (k : Fin n) (u : Fin (n + 1) → ℤ) :
    u - (u k.castSucc - u k.succ) • (eps k.castSucc - eps k.succ) =
      u ∘ Equiv.swap k.castSucc k.succ := by
  have hn : k.castSucc ≠ k.succ := by simp [Fin.ext_iff]
  funext j
  simp only [eps, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    Pi.single_apply, Equiv.swap_apply_def]
  split_ifs <;> subst_vars <;> simp_all

private lemma eps_swap (a b k : Fin N) :
    eps k ∘ Equiv.swap a b = eps (Equiv.swap a b k) := by
  funext i
  simp only [eps, Function.comp_apply, Pi.single_apply, Equiv.swap_apply_eq_iff]

/-- Adjacent swaps act transitively on ordered pairs of distinct coordinates. -/
private lemma movePair (p : Fin (n + 1) → Fin (n + 1) → Prop)
    (step : ∀ (k : Fin n) a b, p a b →
      p (Equiv.swap k.castSucc k.succ a) (Equiv.swap k.castSucc k.succ b))
    {a b : Fin (n + 1)} (hab : a ≠ b) (h : p a b) (i j : Fin (n + 1)) (hij : i ≠ j) :
    p i j := by
  have act (σ : Equiv.Perm (Fin (n + 1))) (x y : Fin (n + 1)) (hh : p x y) : p (σ x) (σ y) := by
    have hσ : σ ∈ Submonoid.closure (Set.range fun k : Fin n => Equiv.swap k.castSucc k.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      trivial
    induction hσ using Submonoid.closure_induction generalizing x y with
    | mem g hg =>
      obtain ⟨k, rfl⟩ := hg
      exact step k x y hh
    | one => exact hh
    | mul g l _ _ hg hl => exact hg _ _ (hl _ _ hh)
  let t := Equiv.swap a i
  have ht : t b ≠ i := by simpa [t] using (Equiv.swap a i).injective.ne hab.symm
  have h' := act (Equiv.swap (t b) j) _ _ (act t _ _ h)
  rw [show t a = i by simp [t], Equiv.swap_apply_of_ne_of_ne ht.symm hij,
    Equiv.swap_apply_left] at h'
  exact h'

private abbrev Pairs (N : ℕ) := ↥(Finset.univ : Finset (Fin N)).offDiag

private lemma pairs_card (N : ℕ) : Nat.card (Pairs N) = N * N - N := by
  simp only [Pairs, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.offDiag_card,
    Finset.card_univ, Fintype.card_fin]

private lemma pair_ne (p : Pairs N) : p.val.1 ≠ p.val.2 :=
  (Finset.mem_offDiag.mp p.property).2.2

private def diff (p : Pairs N) := eps p.val.1 - eps p.val.2

private lemma diff_inj : Function.Injective (diff (N := N)) := by
  rintro ⟨⟨a, b⟩, hp⟩ ⟨⟨c, d⟩, hq⟩ he
  have hab : a ≠ b := (Finset.mem_offDiag.mp hp).2.2
  have ha := congrFun he a
  have hb := congrFun he b
  simp [diff, eps, Pi.single_apply, hab, hab.symm] at ha hb
  have hac : a = c := by split_ifs at ha <;> omega
  have hbd : b = d := by split_ifs at hb <;> omega
  subst c d
  rfl

/-- The increasing order gives the positive sum and the decreasing order its negative. -/
private def signedSum (p : Pairs N) : Fin N → ℤ :=
  if p.val.1 < p.val.2 then eps p.val.1 + eps p.val.2 else -(eps p.val.1 + eps p.val.2)

private def twoAxes (p : Pairs N × Bool) := if p.2 then signedSum p.1 else diff p.1

private lemma diff_ne_sum (p q : Pairs N) : diff p ≠ signedSum q := by
  intro he
  unfold signedSum at he
  split at he
  · have hb := congrFun he p.val.2
    simp [diff, eps, Pi.single_apply, (pair_ne p).symm] at hb
    split_ifs at hb <;> omega
  · have ha := congrFun he p.val.1
    simp [diff, eps, Pi.single_apply, pair_ne p] at ha
    split_ifs at ha <;> omega

private lemma sum_inj : Function.Injective (signedSum (N := N)) := by
  intro p q he
  have hp := pair_ne p
  have hq := pair_ne q
  have ha := congrFun he p.val.1
  have hb := congrFun he p.val.2
  have him : p.val.1 = q.val.1 ∧ p.val.2 = q.val.2 := by
    simp [signedSum, ite_apply, eps, Pi.single_apply, hp, hp.symm] at ha hb
    grind
  exact Subtype.ext (Prod.ext him.1 him.2)

private lemma twoAxes_inj : Function.Injective (twoAxes (N := N)) := by
  rintro ⟨p, s⟩ ⟨q, t⟩ he
  cases s <;> cases t
  · exact Prod.ext (diff_inj he) rfl
  · exact (diff_ne_sum p q he).elim
  · exact (diff_ne_sum q p he.symm).elim
  · exact Prod.ext (sum_inj he) rfl

private def axis (d : ℤ) (p : Fin N × Bool) :=
  if p.2 then d • eps p.1 else -(d • eps p.1)

private lemma axis_inj {d : ℤ} (hd : d ≠ 0) : Function.Injective (axis (N := N) d) := by
  rintro ⟨a, s⟩ ⟨b, t⟩ he
  have ha := congrFun he a
  cases s <;> cases t <;> simp [axis, eps, Pi.single_apply] at ha ⊢ <;>
    (try split_ifs at ha) <;> grind

/-- The two orientations have the same permutation action. The last simple root is
`d` times the last axis, so that `c * d = 2` makes the last reflection change its sign. -/
private lemma classical_counts {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} {y : ℚ}
    (hn : 1 ≤ n) (h : HasNumbering T i M (fun j => if j.val + 1 = n + 1 then y else x))
    (c d : ℤ) (hcd : c * d = 2)
    (chain : ∀ k : Fin n, col M k.castSucc = labels c (eps k.castSucc - eps k.succ))
    (last : col M (Fin.last n) = labels c (d • eps (Fin.last n))) :
    2 * (n + 1) * n ≤ rootCount T i x ∧ 2 * (n + 1) ≤ rootCount T i y := by
  obtain ⟨e, _, hm, hx⟩ := h
  have hc : c ≠ 0 := by intro he; simp [he] at hcd
  have hd : d ≠ 0 := by intro he; simp [he] at hcd
  have swap (k : Fin n) {u : Fin (n + 1) → ℤ} {z : ℚ} (hu : Occurs T e z (labels c u)) :
      Occurs T e z (labels c (u ∘ Equiv.swap k.castSucc k.succ)) := by
    have hr := hu.reflect hm k.castSucc
    rw [chain, labels_chain, ← map_smul, ← map_sub, swap_eq] at hr
    exact hr
  have axes (a : Fin (n + 1)) : Occurs T e y (labels c (d • eps a)) := by
    induction a using Fin.reverseInduction with
    | last =>
      rw [← last]
      exact simple hm _ (by simp [hx])
    | cast k ih =>
      have hs : Occurs T e y (labels c (d • (eps k.succ ∘ Equiv.swap k.castSucc k.succ))) :=
        swap k ih
      rwa [eps_swap, Equiv.swap_apply_right] at hs
  let k : Fin n := ⟨0, hn⟩
  have hk : k.castSucc ≠ k.succ := by simp [Fin.ext_iff]
  have diffs (a b : Fin (n + 1)) (hab : a ≠ b) :
      Occurs T e x (labels c (eps a - eps b)) := by
    refine movePair (fun u v => Occurs T e x (labels c (eps u - eps v))) ?_ hk ?_ a b hab
    · intro l u v h
      rw [← eps_swap, ← eps_swap]
      exact swap l h
    · rw [← chain]
      exact simple hm _ (by simp [hx, k.isLt.ne])
  have sums (a b : Fin (n + 1)) (hab : a ≠ b) :
      Occurs T e x (labels c (eps a + eps b)) := by
    have hz : k.castSucc ≠ Fin.last n := by simp
    refine movePair (fun u v => Occurs T e x (labels c (eps u + eps v))) ?_ hz ?_ a b hab
    · intro l u v h
      rw [← eps_swap, ← eps_swap]
      exact swap l h
    · have hr := (diffs _ _ hz).reflect hm (Fin.last n)
      have ht : labels c (eps k.castSucc - eps (Fin.last n)) (Fin.last n) = -c := by
        rw [labels_last]
        simp [eps, hz.symm]
      rw [ht, last, ← map_smul, ← map_sub, smul_smul, neg_mul, hcd,
        neg_smul, two_smul, sub_neg_eq_add, ← add_assoc, sub_add_cancel] at hr
      exact hr
  constructor
  · have card : Nat.card (Pairs (n + 1) × Bool) = 2 * (n + 1) * n := by
      rw [Nat.card_prod, pairs_card, Nat.card_eq_fintype_card, Fintype.card_bool,
        Nat.mul_add (n + 1) n 1, mul_one, Nat.add_sub_cancel]
      ring
    rw [← card]
    apply count (e := e) (labels c ∘ twoAxes) ((labels_inj hc).comp twoAxes_inj)
    rintro ⟨p, s⟩
    have h := sums _ _ (pair_ne p)
    cases s
    · exact diffs _ _ (pair_ne p)
    · change Occurs T e x (labels c (signedSum p))
      unfold signedSum
      split
      · exact h
      · rw [map_neg]
        exact h.neg
  · have card : Nat.card (Fin (n + 1) × Bool) = 2 * (n + 1) := by
      simp [Nat.card_eq_fintype_card, mul_comm]
    rw [← card]
    apply count (e := e) (labels c ∘ axis d) ((labels_inj hc).comp (axis_inj hd))
    rintro ⟨a, s⟩
    cases s
    · simpa only [Function.comp_apply, axis, Bool.false_eq_true, ↓reduceIte, map_neg] using
        (axes a).neg
    · exact axes a

private lemma bc {a : ℚ} (hn : 1 ≤ n)
    (h : HasNumbering T i (CartanMatrix.B (n + 1))
      (fun j => if j.val + 1 = n + 1 then 2 * a else a)) :
    EnoughRoots (rootCount T i) a (.BC (n + 1)) := by
  refine classical_counts hn h 1 2 rfl ?_ ?_
  · intro k
    funext j
    cases j using Fin.lastCases <;>
      simp only [col, CartanMatrix.B, Matrix.of_apply, labels_last, labels_chain, Pi.sub_apply,
        eps, Pi.single_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_last] <;>
      split_ifs <;> omega
  · funext j
    cases j using Fin.lastCases <;>
      simp only [col, CartanMatrix.B, Matrix.of_apply, labels_last, labels_chain, Pi.smul_apply,
        smul_eq_mul, eps, Pi.single_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_last] <;>
      split_ifs <;> omega

private lemma cb {a : ℚ} (hn : 1 ≤ n)
    (h : HasNumbering T i (CartanMatrix.C (n + 1))
      (fun j => if j.val + 1 = n + 1 then a else 2 * a)) :
    EnoughRoots (rootCount T i) a (.CB (n + 1)) := by
  refine And.symm (classical_counts hn h 2 1 rfl ?_ ?_)
  · intro k
    funext j
    cases j using Fin.lastCases <;>
      simp only [col, CartanMatrix.C, Matrix.of_apply, labels_last, labels_chain, Pi.sub_apply,
        eps, Pi.single_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_last] <;>
      split_ifs <;> omega
  · funext j
    cases j using Fin.lastCases <;>
      simp only [col, CartanMatrix.C, Matrix.of_apply, labels_last, labels_chain, Pi.smul_apply,
        smul_eq_mul, eps, Pi.single_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_last] <;>
      split_ifs <;> omega

end ClassicalTypes

/-! ## The exceptional diagrams -/

private def signed {m : ℕ} (v : Fin m → Fin n → ℤ) (p : Bool × Fin m) : Fin n → ℤ :=
  if p.1 then v p.2 else -(v p.2)

/-- In each table a row is either a simple root of the given scale or the
reflection of a strictly earlier row. Injectivity is checked with both signs. -/
private lemma exceptional {m : ℕ}
    (hm : ∀ s j, B.datum.datum.pairing (e s).val.val (e j).val.val = M j s)
    (v : Fin m → Fin n → ℤ) (parent : Fin m → Fin m) (s : Fin m → Fin n)
    (initial : Fin n → Prop) (hx : ∀ j, initial j → scales T i (e j) = x)
    (step : ∀ j, (initial (s j) ∧ v j = col M (s j)) ∨
      (parent j < j ∧ v j = v (parent j) - v (parent j) (s j) • col M (s j)))
    (hinj : Function.Injective (signed v)) : 2 * m ≤ rootCount T i x := by
  have all (j : Fin m) : Occurs T e x (v j) := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      rcases step j with ⟨hs, he⟩ | ⟨hlt, he⟩
      · rw [he]
        exact simple hm _ (hx _ hs)
      · rw [he]
        exact (ih _ hlt).reflect hm _
  have card : Nat.card (Bool × Fin m) = 2 * m := by simp [Nat.card_eq_fintype_card]
  rw [← card]
  apply count (e := e) (signed v) hinj
  rintro ⟨b, j⟩
  cases b
  · exact (all j).neg
  · exact all j

/-- Pairing vectors at the lower scale, starting with the first two columns of `F₄`. -/
private def fLow : Fin 12 → Fin 4 → ℤ :=
  ![![2, -1, 0, 0], ![-1, 2, -1, 0], ![1, 1, -1, 0], ![-1, 0, 1, -1],
    ![1, -1, 1, -1], ![-1, 0, 0, 1], ![0, 1, 0, -1], ![1, -1, 0, 1],
    ![0, 1, -1, 1], ![0, -1, 1, 0], ![-1, 1, 0, 0], ![1, 0, 0, 0]]

/-- Pairing vectors at the higher scale, starting with the last two columns of `F₄`. -/
private def fHigh : Fin 12 → Fin 4 → ℤ :=
  ![![0, -2, 2, -1], ![0, 0, -1, 2], ![-2, 2, 0, -1], ![0, -2, 1, 1],
    ![2, 0, 0, -1], ![-2, 2, -1, 1], ![2, 0, -1, 1], ![-2, 0, 1, 0],
    ![2, -2, 1, 0], ![0, 2, -1, 0], ![0, 0, 1, -1], ![0, 0, 0, 1]]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private lemma f4 {a : ℚ} (h : Numbered T i a .F4) : EnoughRoots (rootCount T i) a .F4 := by
  obtain ⟨e, _, hm, hb⟩ := h
  constructor
  · refine exceptional hm fLow ![0, 0, 0, 1, 2, 3, 4, 4, 6, 8, 9, 10]
      ![0, 1, 1, 2, 2, 3, 1, 3, 3, 2, 1, 0] (fun j => j.val < 2) ?_ ?_ ?_
    · intro j hj
      simp [hb, hj]
    · decide
    · decide
  · refine exceptional hm fHigh ![0, 0, 0, 0, 2, 2, 4, 5, 6, 8, 9, 10]
      ![2, 3, 1, 3, 0, 3, 3, 2, 2, 1, 2, 3] (fun j => ¬ j.val < 2) ?_ ?_ ?_
    · intro j hj
      simp [hb, hj]
    · decide
    · decide

private lemma g2 {a : ℚ} (h : Numbered T i a .G2) : EnoughRoots (rootCount T i) a .G2 := by
  obtain ⟨e, _, hm, hb⟩ := h
  constructor
  · refine exceptional hm ![![2, -1], ![-1, 1], ![1, 0]] ![0, 0, 1] ![0, 1, 0]
      (fun j => j.val = 0) ?_ ?_ ?_
    · intro j hj
      simp [hb, hj]
    · decide
    · decide
  · refine exceptional hm ![![-3, 2], ![3, -1], ![0, 1]] ![0, 0, 1] ![1, 0, 1]
      (fun j => j.val ≠ 0) ?_ ?_ ?_
    · intro j hj
      simp [hb, hj]
    · decide
    · decide

end DescentRootCount

open DescentRootCount

/-- Lower bounds for both signed root counts of every simultaneous numbering. -/
theorem descentRootCount : DescentRootCountStatement := by
  intro F _ G B T i a k _ h
  cases k with
  | identity => exact h
  | BC n =>
    obtain ⟨hn, h⟩ := h
    cases n with
    | zero => omega
    | succ n => exact bc (by omega) h
  | CB n =>
    obtain ⟨hn, h⟩ := h
    cases n with
    | zero => omega
    | succ n => exact cb (by omega) h
  | F4 => exact f4 h
  | G2 => exact g2 h

end Langlands.Stabilization.Descent
