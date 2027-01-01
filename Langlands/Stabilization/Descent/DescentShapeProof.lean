import Langlands.Stabilization.Descent.DescentShape
import Langlands.LinearAlgebra.FiniteCartanClassification
import Langlands.LinearAlgebra.CartanBNumbering
import Langlands.LinearAlgebra.CartanDNumbering
import Langlands.LinearAlgebra.CartanG2Numbering
import Langlands.LinearAlgebra.CartanF4Root
import Langlands.LinearAlgebra.CartanE7Root
import Langlands.LinearAlgebra.CartanE6ParabolicRootCounts
import Langlands.LinearAlgebra.RootDatumPathUniqueness
import Langlands.LinearAlgebra.TypeDNumberedLinear
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
import Mathlib.GroupTheory.Perm.Sign

/-! # Connected Cartan diagrams with a nonidentity symmetry -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Descent

open DescentRank DescentGeometry Langlands.LinearAlgebra

namespace DescentGeometry

variable {J X Y : Type} [AddCommGroup X] [AddCommGroup Y] {Q : RootDatum J X Y}

section Classification

open Matrix

/-- Symmetrize on the right using squared root lengths on the integral root span. -/
private lemma positiveGram [Finite J] [DecidableEq J] (b : Q.Base) :
    ∃ d : b.support → ℤ, (∀ i, 0 < d i) ∧ (b.cartanMatrix * diagonal d).PosDef := by
  let := Fintype.ofFinite J
  let B := Q.posRootForm ℤ
  let d := fun i : b.support => B.rootLength i
  refine ⟨d, fun i => B.rootLength_pos i, ?_⟩
  have he : b.cartanMatrix * diagonal d =
      (2 : ℤ) • B.posForm.toMatrix b.toWeightBasisInt := by
    ext i j
    simp only [mul_diagonal, Matrix.smul_apply, LinearMap.BilinForm.toMatrix_apply,
      Int.zsmul_eq_mul, d]
    apply FaithfulSMul.algebraMap_injective ℤ ℤ
    simp only [map_mul, RootPairing.RootPositiveForm.algebraMap_rootLength,
      RootPairing.Base.algebraMap_cartanMatrixIn_apply, RootPairing.Base.coe_toWeightBasisInt_apply,
      RootPairing.RootPositiveForm.algebraMap_posForm, map_ofNat]
    exact (B.two_mul_apply_root_root i j).symm
  rw [he]
  apply Matrix.PosDef.smul _ two_pos
  have hs : B.posForm.IsSymm := by
    simpa only [LinearMap.BilinForm.isSymm_iff] using B.isSymm_posForm
  rw [← LinearMap.BilinForm.posDef_toQuadraticMap_iff_matrix _ _ hs]
  simpa only [B, RootPairing.posRootForm_eq] using Q.posRootForm_rootFormIn_posDef ℤ

private lemma finiteCartan [Finite J] [DecidableEq J] (b : Q.Base) :
    (Matrix.of fun i j : b.support => Q.pairing i j).IsFiniteCartan := by
  have hM : (Matrix.of fun i j : b.support => Q.pairing i j) = b.cartanMatrix := by
    ext i j
    simpa using (b.algebraMap_cartanMatrixIn_apply ℤ i j).symm
  rw [hM]
  refine ⟨b.cartanMatrix_apply_same, b.cartanMatrix_le_zero_of_ne,
    fun _ _ => b.cartanMatrix_apply_eq_zero_iff_symm, ?_⟩
  obtain ⟨d, hd, h⟩ := positiveGram (Q := Q.flip) b.flip
  refine ⟨d, hd, ?_⟩
  rw [← Matrix.PosDef.transpose_iff] at h
  simp only [transpose_mul, diagonal_transpose] at h
  exact h

private lemma reflPair (i j k : J) :
    Q.pairing (Q.reflectionPerm j i) k = Q.pairing i k - Q.pairing i j * Q.pairing j k := by
  change Q.coroot' k (Q.root _) = _
  rw [Q.root_reflectionPerm, Q.reflection_apply_root, map_sub, map_smul, smul_eq_mul]
  rfl

/-- Extend a coloring with no cross-pairings from the base to all roots. -/
private lemma constantColor [Finite J] [Q.IsReduced] (b : Q.Base)
    (hc : ∀ i j : J, Relation.ReflTransGen (fun r s => Q.pairing r s ≠ 0) i j)
    (f : b.support → Bool) (hf : ∀ i j, f i ≠ f j → Q.pairing i.val j.val = 0)
    (i j : b.support) : f i = f j := by
  have : Module.IsReflexive ℤ X := .of_isPerfPair Q.toLinearMap
  let side (a : J) (c : Bool) := ∀ k : b.support, c ≠ f k → Q.pairing a k = 0
  have extend (a : J) : ∃ c, side a c ∧ ∀ r d, side r d → d ≠ c → Q.pairing r a = 0 := by
    apply b.induction_reflect a
    · rintro t ⟨c, hs, ht⟩
      exact ⟨c, fun k hk => by simp [hs k hk], fun r d hr hd => by simp [ht r d hr hd]⟩
    · intro t ht
      exact ⟨f ⟨t, ht⟩, hf ⟨t, ht⟩, fun _ _ hr => hr ⟨t, ht⟩⟩
    · rintro t u ⟨c, hs, ht⟩ hu
      have hu' := fun h => hs ⟨u, hu⟩ h
      refine ⟨c, fun k hk => ?_, fun r d hr hd => ?_⟩
      · rw [reflPair, hs k hk]
        by_cases h : c = f ⟨u, hu⟩
        · simp [hf ⟨u, hu⟩ k (h ▸ hk)]
        · simp [hu' h]
      · rw [Q.pairing_reflectionPerm, reflPair, ht r d hr hd]
        by_cases h : d = f ⟨u, hu⟩
        · have hut : Q.pairing u t = 0 :=
            Q.pairing_eq_zero_iff.mpr (hu' (fun e => hd (h.trans e.symm)))
          simp [hut]
        · simp [hr ⟨u, hu⟩ h]
  have propagate (a : J) (ha : Relation.ReflTransGen (fun r s => Q.pairing r s ≠ 0) i.val a) :
      side a (f i) := by
    induction ha with
    | refl => exact hf i
    | @tail r s _ hrs ih =>
      obtain ⟨c, hs, ht⟩ := extend s
      rwa [show f i = c from by_contra fun h => hrs (ht r (f i) ih h)]
  by_contra h
  simpa using propagate j (hc i j) j h

private lemma indecomposable [Finite J] [Q.IsReduced] (b : Q.Base)
    (hc : ∀ i j : J, Relation.ReflTransGen (fun r s => Q.pairing r s ≠ 0) i j) :
    (Matrix.of fun i j : b.support => Q.pairing i j).IsIndecomposable := by
  have : Module.IsReflexive ℤ X := .of_isPerfPair Q.toLinearMap
  intro m n A B D e he
  by_contra! ⟨hm, hn⟩
  let f := fun i => (e.symm i).isLeft
  have hf : ∀ i j, f i ≠ f j → Q.pairing i.val j.val = 0 := by
    intro i j hij
    have hrev : Q.pairing i.val j.val = 0 ↔ Q.pairing j.val i.val = 0 := Q.pairing_eq_zero_iff
    change (Matrix.of fun i j : b.support => Q.pairing i j) i j = 0 ↔
      (Matrix.of fun i j : b.support => Q.pairing i j) j i = 0 at hrev
    change (Matrix.of fun i j : b.support => Q.pairing i j) i j = 0
    rw [he] at hrev ⊢
    dsimp [f] at hij
    cases hi : e.symm i <;> cases hj : e.symm j <;>
      simp [hi, hj, Matrix.reindex_apply] at hij hrev ⊢
    exact hrev
  have h := constantColor b hc f hf (e (.inl ⟨0, by omega⟩)) (e (.inr ⟨0, by omega⟩))
  simp [f] at h

end Classification

section Coordinates

variable {n N : ℕ}

private def mirror (u x : Fin N → ℤ) : Fin N → ℤ := x - (x ⬝ᵥ u) • u

/-- Realize the roots in coordinates on the integral root span, with the
simple reflections determined by a prescribed Gram matrix. -/
private lemma realization (b : Q.Base) (e : b.support ≃ Fin n) (u : Fin n → Fin N → ℤ)
    (hu : LinearIndependent ℤ u)
    (hg : ∀ i j, Q.pairing (e.symm i).val (e.symm j).val = u i ⬝ᵥ u j) :
    ∃ v : J → Fin N → ℤ, Function.Injective v ∧
      (∀ i, v (e.symm i).val = u i) ∧ (∀ r, v (Q.reflectionPerm r r) = -v r) ∧
      (∀ i r, v (Q.reflectionPerm (e.symm i).val r) = mirror (u i) (v r)) := by
  let B := b.toWeightBasisInt.reindex e
  have hB (i : Fin n) : B i = Q.rootSpanMem ℤ (e.symm i) := by
    apply Subtype.ext
    simp [B]
  let L := B.constr ℤ u
  have hL (i : Fin n) : L (Q.rootSpanMem ℤ (e.symm i)) = u i := by
    rw [← hB, Module.Basis.constr_basis]
  refine ⟨fun r => L (Q.rootSpanMem ℤ r), ?_, hL, ?_, ?_⟩
  · intro r s h
    have hr := B.injective_constr_of_linearIndependent (R₂ := ℤ) hu h
    exact Q.root.injective (congrArg Subtype.val hr)
  · intro r
    dsimp only
    rw [Q.rootSpanMem_reflectionPerm_self, map_neg]
  · intro i r
    have hp : (Q.coroot' (e.symm i)).comp (Q.rootSpan ℤ).subtype =
        ((dotProductBilin ℤ ℤ).flip (u i)).comp L := by
      apply B.ext
      intro j
      rw [hB, LinearMap.comp_apply, LinearMap.comp_apply, hL]
      exact hg j i
    have hpr : Q.pairing r (e.symm i) = L (Q.rootSpanMem ℤ r) ⬝ᵥ u i :=
      DFunLike.congr_fun hp (Q.rootSpanMem ℤ r)
    have h : Q.rootSpanMem ℤ (Q.reflectionPerm (e.symm i) r) =
        Q.rootSpanMem ℤ r - Q.pairing r (e.symm i) • Q.rootSpanMem ℤ (e.symm i) := by
      apply Subtype.ext
      exact (Q.reflectionPerm_root _ _).symm
    dsimp only
    rw [h, map_sub, map_smul, hL, hpr]
    rfl

private lemma rootCard {I K V : Type} {v : I → V} {w : K → V}
    (hv : Function.Injective v) (hw : Function.Injective w) (h : Set.range v = Set.range w) :
    Nat.card I = Nat.card K := by
  rw [Nat.card_congr (Equiv.ofInjective v hv), Nat.card_congr (Equiv.ofInjective w hw), h]

private def eps (a : Fin N) : Fin N → ℤ := Pi.single a 1

private lemma mirror_sub (a b : Fin N) (hab : a ≠ b) (x : Fin N → ℤ) :
    mirror (eps a - eps b) x = x ∘ Equiv.swap a b := by
  funext k
  simp only [mirror, eps, dotProduct_sub, dotProduct_single, mul_one, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Function.comp_apply, Pi.single_apply, Equiv.swap_apply_def]
  split_ifs <;> subst_vars <;> simp_all

private lemma eps_swap (a b k : Fin N) :
    eps k ∘ Equiv.swap a b = eps (Equiv.swap a b k) := by
  funext i
  simp only [eps, Function.comp_apply, Pi.single_apply, Equiv.swap_apply_eq_iff]

/-- Adjacent transpositions act transitively on ordered pairs of distinct positions. -/
private lemma movePairs (p : Fin (n + 1) → Fin (n + 1) → Prop)
    (step : ∀ (k : Fin n) i j, p i j →
      p (Equiv.swap k.castSucc k.succ i) (Equiv.swap k.castSucc k.succ j))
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

private def pair (i j : Fin N) (h : i ≠ j) : Pairs N :=
  ⟨(i, j), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, h⟩⟩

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

private lemma step_ne (i : Fin n) : i.castSucc ≠ i.succ := by
  simp [Fin.ext_iff]

private lemma allDifferences {v : J → Fin (n + 1) → ℤ}
    (h : ∀ i : Fin n, eps i.castSucc - eps i.succ ∈ Set.range v)
    (hs : ∀ (i : Fin n) x, x ∈ Set.range v → x ∘ Equiv.swap i.castSucc i.succ ∈ Set.range v)
    (hn : 1 ≤ n) (i j : Fin (n + 1)) (hij : i ≠ j) : eps i - eps j ∈ Set.range v := by
  let k : Fin n := ⟨0, hn⟩
  refine movePairs (fun x y => eps x - eps y ∈ Set.range v) ?_
    (step_ne k) (h k) i j hij
  intro l x y hx
  let t := Equiv.swap l.castSucc l.succ
  have hh : eps x ∘ t - eps y ∘ t ∈ Set.range v := hs l _ hx
  simp only [t, eps_swap] at hh
  exact hh

/-- Simple reflection induction gives one containment in the coordinate enumeration. -/
private lemma closedImage [Finite J] [Q.IsReduced] (b : Q.Base) (e : b.support ≃ Fin n)
    {v : J → Fin N → ℤ} {u : Fin n → Fin N → ℤ}
    (hv : ∀ i, v (e.symm i).val = u i) (neg : ∀ r, v (Q.reflectionPerm r r) = -v r)
    (refl : ∀ i r, v (Q.reflectionPerm (e.symm i).val r) = mirror (u i) (v r))
    (S : Set (Fin N → ℤ)) (simple : ∀ i, u i ∈ S) (hneg : ∀ x ∈ S, -x ∈ S)
    (stable : ∀ i x, x ∈ S → mirror (u i) x ∈ S) : Set.range v ⊆ S := by
  rintro _ ⟨r, rfl⟩
  apply b.induction_reflect r (p := fun t => v t ∈ S)
  · intro t ht
    rw [neg]
    exact hneg _ ht
  · intro t ht
    have h := hv (e ⟨t, ht⟩)
    rw [Equiv.symm_apply_apply] at h
    rw [h]
    exact simple _
  · intro t j ht hj
    have he := refl (e ⟨j, hj⟩) t
    rw [Equiv.symm_apply_apply] at he
    rw [he]
    exact stable _ _ ht

/-- All ordered differences occur, with no repetition. -/
private lemma countA [Finite J] [Q.IsReduced] (b : Q.Base) (e : b.support ≃ Fin n)
    (hn : 1 ≤ n) (h : ∀ i j, Q.pairing (e.symm i).val (e.symm j).val = CartanMatrix.A n i j) :
    Nat.card J = (n + 1) * (n + 1) - (n + 1) := by
  let u := fun i : Fin n => eps i.castSucc - eps i.succ
  have hu : LinearIndependent ℤ u := by
    have he : u = TypeDNumberedVectors.simple (show 2 ≤ n + 1 by omega) ∘ Fin.castSucc := by
      funext i
      rw [Function.comp_apply, TypeDNumberedVectors.simple_chain _ _ (by simp)]
      rfl
    rw [he]
    exact (TypeDNumberedVectors.linearIndependent_simple _).comp _ (Fin.castSucc_injective n)
  have hg (i j : Fin n) : Q.pairing (e.symm i).val (e.symm j).val = u i ⬝ᵥ u j := by
    rw [h]
    simp only [u, eps, sub_dotProduct, dotProduct_sub, single_dotProduct, one_mul,
      Pi.single_apply, CartanMatrix.A, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  obtain ⟨v, hi, hv, neg, refl⟩ := realization b e u hu hg
  rw [← pairs_card]
  apply rootCard hi diff_inj
  apply Set.Subset.antisymm
  · apply closedImage b e hv neg refl
    · exact fun i => ⟨pair i.castSucc i.succ (step_ne i), rfl⟩
    · rintro _ ⟨p, rfl⟩
      exact ⟨pair _ _ (pair_ne p).symm, (neg_sub _ _).symm⟩
    · rintro i _ ⟨p, rfl⟩
      let t := Equiv.swap i.castSucc i.succ
      refine ⟨pair _ _ (t.injective.ne (pair_ne p)), ?_⟩
      dsimp only [u]
      rw [mirror_sub _ _ (step_ne i)]
      exact congrArg₂ (· - ·) (eps_swap _ _ _).symm (eps_swap _ _ _).symm
  · rintro _ ⟨p, rfl⟩
    refine allDifferences (fun i => ⟨_, hv i⟩) ?_ hn _ _ (pair_ne p)
    rintro i _ ⟨r, rfl⟩
    refine ⟨_, (refl i r).trans ?_⟩
    exact mirror_sub _ _ (step_ne i) _

/-! In type D a second copy of the ordered pairs encodes sums. The order of
the two entries specifies the common sign. -/

private def signedSum (p : Pairs N) : Fin N → ℤ :=
  if p.val.1 < p.val.2 then eps p.val.1 + eps p.val.2 else -(eps p.val.1 + eps p.val.2)

private def vectorD (p : Pairs N × Bool) := if p.2 then signedSum p.1 else diff p.1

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

private lemma vectorD_inj : Function.Injective (vectorD (N := N)) := by
  rintro ⟨p, s⟩ ⟨q, t⟩ he
  cases s <;> cases t
  · exact Prod.ext (diff_inj he) rfl
  · exact (diff_ne_sum p q he).elim
  · exact (diff_ne_sum q p he.symm).elim
  · exact Prod.ext (sum_inj he) rfl

private def signedPair (x : Fin N → ℤ) : Prop :=
  ∃ (a b : Fin N) (s t : ℤ), a ≠ b ∧ (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
    x = s • eps a + t • eps b

private lemma sum_mem (a b : Fin N) (h : a ≠ b) :
    eps a + eps b ∈ Set.range vectorD ∧ -(eps a + eps b) ∈ Set.range vectorD := by
  rcases lt_or_gt_of_ne h with hl | hl
  · exact ⟨⟨(pair a b h, true), by simp [vectorD, signedSum, pair, hl]⟩,
      ⟨(pair b a h.symm, true), by simp [vectorD, signedSum, pair, hl.not_gt, add_comm]⟩⟩
  · exact ⟨⟨(pair b a h.symm, true), by simp [vectorD, signedSum, pair, hl, add_comm]⟩,
      ⟨(pair a b h, true), by simp [vectorD, signedSum, pair, hl.not_gt]⟩⟩

private lemma signedPair_mem {x : Fin N → ℤ} (hx : signedPair x) : x ∈ Set.range vectorD := by
  obtain ⟨a, b, s, t, h, hs, ht, rfl⟩ := hx
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · simpa using (sum_mem a b h).1
  · exact ⟨(pair a b h, false), by simp [vectorD, diff, pair, sub_eq_add_neg]⟩
  · exact ⟨(pair b a h.symm, false), by simp [vectorD, diff, pair, sub_eq_add_neg, add_comm]⟩
  · simpa [add_comm] using (sum_mem a b h).2

private lemma signedPair_neg {x : Fin N → ℤ} (hx : signedPair x) : signedPair (-x) := by
  obtain ⟨a, b, s, t, h, hs, ht, rfl⟩ := hx
  exact ⟨a, b, -s, -t, h, by omega, by omega, by simp [add_comm]⟩

private lemma mirror_sum_eps (a b : Fin N) (h : a ≠ b) (i : Fin N) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧
      mirror (eps a + eps b) (eps i) = c • eps (Equiv.swap a b i) := by
  by_cases hi : i = a
  · subst i
    refine ⟨-1, Or.inr rfl, ?_⟩
    simp [mirror, eps, dotProduct_add, h]
  by_cases hj : i = b
  · subst i
    refine ⟨-1, Or.inr rfl, ?_⟩
    simp [mirror, eps, dotProduct_add, h.symm]
  · refine ⟨1, Or.inl rfl, ?_⟩
    simp [mirror, eps, dotProduct_add, hi, hj,
      Equiv.swap_apply_of_ne_of_ne hi hj]

private lemma signedPair_mirror {u x : Fin N → ℤ} (a b : Fin N) (h : a ≠ b)
    (hu : u = eps a - eps b ∨ u = eps a + eps b) (hx : signedPair x) :
    signedPair (mirror u x) := by
  have aux (i : Fin N) : ∃ c : ℤ, (c = 1 ∨ c = -1) ∧
      mirror u (eps i) = c • eps (Equiv.swap a b i) := by
    rcases hu with rfl | rfl
    · exact ⟨1, Or.inl rfl, by rw [one_smul, mirror_sub _ _ h, eps_swap]⟩
    · exact mirror_sum_eps a b h i
  obtain ⟨i, j, s, t, hij, hs, ht, rfl⟩ := hx
  obtain ⟨c, hc, hi⟩ := aux i
  obtain ⟨d, hd, hj⟩ := aux j
  have mulSign (r q : ℤ) (hr : r = 1 ∨ r = -1) (hq : q = 1 ∨ q = -1) :
      r * q = 1 ∨ r * q = -1 := by rcases hr with rfl | rfl <;> rcases hq with rfl | rfl <;> decide
  refine ⟨_, _, s * c, t * d, (Equiv.swap a b).injective.ne hij,
    mulSign _ _ hs hc, mulSign _ _ ht hd, ?_⟩
  rw [mul_smul, mul_smul, ← hi, ← hj]
  simp only [mirror, add_dotProduct, smul_dotProduct, smul_eq_mul, add_smul, smul_sub, mul_smul]
  abel

/-- The differences and the signed sums exhaust the roots in type D. -/
private lemma countD [Finite J] [Q.IsReduced] (b : Q.Base) (e : b.support ≃ Fin n)
    (hn : 4 ≤ n) (h : ∀ i j, Q.pairing (e.symm i).val (e.symm j).val = CartanMatrix.D n i j) :
    Nat.card J = (n * n - n) * 2 := by
  cases n with
  | zero => omega
  | succ m =>
    let u := TypeDNumberedVectors.simple (show 2 ≤ m + 1 by omega)
    have hg (i j : Fin (m + 1)) : Q.pairing (e.symm i).val (e.symm j).val = u i ⬝ᵥ u j :=
      (h i j).trans (TypeDNumberedVectors.dotProduct_simple hn i j).symm
    obtain ⟨v, hi, hv, neg, refl⟩ := realization b e u
      (TypeDNumberedVectors.linearIndependent_simple _) hg
    have hu (i : Fin (m + 1)) : ∃ a b, a ≠ b ∧ (u i = eps a - eps b ∨ u i = eps a + eps b) := by
      by_cases hi : i.val + 1 < m + 1
      · exact ⟨i, ⟨i.val + 1, hi⟩, by simp [Fin.ext_iff], Or.inl
          (TypeDNumberedVectors.simple_chain _ i hi)⟩
      · exact ⟨⟨m + 1 - 2, by omega⟩, ⟨m + 1 - 1, by omega⟩, by rw [ne_eq, Fin.ext_iff]; dsimp; omega,
          Or.inr (by simp [u, TypeDNumberedVectors.simple, hi, eps])⟩
    have chain (k : Fin m) : u k.castSucc = eps k.castSucc - eps k.succ :=
      TypeDNumberedVectors.simple_chain _ _ (by simp)
    have swaps (k : Fin m) (x) (hx : x ∈ Set.range v) :
        x ∘ Equiv.swap k.castSucc k.succ ∈ Set.range v := by
      obtain ⟨r, rfl⟩ := hx
      refine ⟨_, (refl k.castSucc r).trans ?_⟩
      rw [chain, mirror_sub _ _ (step_ne k)]
    have sums (i j : Fin (m + 1)) (hij : i ≠ j) : eps i + eps j ∈ Set.range v := by
      let a : Fin (m + 1) := ⟨m + 1 - 2, by omega⟩
      let z : Fin (m + 1) := ⟨m + 1 - 1, by omega⟩
      have haz : a ≠ z := by rw [ne_eq, Fin.ext_iff]; dsimp [a, z]; omega
      have hz : eps a + eps z ∈ Set.range v :=
        ⟨_, (hv z).trans (TypeDNumberedVectors.simple_last _)⟩
      refine movePairs (fun x y => eps x + eps y ∈ Set.range v) ?_ haz hz i j hij
      intro k x y hx
      let t := Equiv.swap k.castSucc k.succ
      have hh : eps x ∘ t + eps y ∘ t ∈ Set.range v := swaps k _ hx
      simp only [t, eps_swap] at hh
      exact hh
    have hcard : Nat.card (Pairs (m + 1) × Bool) = ((m + 1) * (m + 1) - (m + 1)) * 2 := by
      rw [Nat.card_prod, pairs_card, show Nat.card Bool = 2 by simp]
    rw [← hcard]
    apply rootCard hi vectorD_inj
    apply Set.Subset.antisymm
    · refine Set.Subset.trans (b := {x | signedPair x}) ?_ (fun _ hx => signedPair_mem hx)
      apply closedImage b e hv neg refl
      · intro i
        obtain ⟨a, z, haz, h' | h'⟩ := hu i
        · exact ⟨a, z, 1, -1, haz, Or.inl rfl, Or.inr rfl, by simp [h', sub_eq_add_neg]⟩
        · exact ⟨a, z, 1, 1, haz, Or.inl rfl, Or.inl rfl, by simp [h']⟩
      · exact fun _ hx => signedPair_neg hx
      · intro i x hx
        obtain ⟨a, z, haz, h'⟩ := hu i
        exact signedPair_mirror a z haz h' hx
    · rintro _ ⟨⟨p, c⟩, rfl⟩
      cases c
      · exact allDifferences (fun k => ⟨_, (hv k.castSucc).trans (chain k)⟩) swaps (by omega)
          _ _ (pair_ne p)
      · change signedSum p ∈ Set.range v
        unfold signedSum
        have hs := sums _ _ (pair_ne p)
        split
        · exact hs
        · obtain ⟨r, hr⟩ := hs
          exact ⟨_, (neg r).trans (congrArg Neg.neg hr)⟩

end Coordinates

section Symmetries

variable {n : ℕ}

private lemma numbered {I : Type} {C : I → I → ℤ} {M : Matrix (Fin n) (Fin n) ℤ}
    (e : I ≃ Fin n) (he : ∀ i j, C i j = M (e i) (e j))
    {δ : Equiv.Perm I} (hne : δ ≠ 1) (hδ : ∀ i j, C (δ i) (δ j) = C i j) :
    ∃ σ : Equiv.Perm (Fin n), σ ≠ 1 ∧ orderOf δ = orderOf σ ∧
      (∀ i j, M (σ i) (σ j) = M i j) := by
  refine ⟨e.permCongrHom δ, ?_, ?_, ?_⟩
  · exact fun h => hne (e.permCongrHom.injective (h.trans (map_one _).symm))
  · exact (orderOf_injective e.permCongrHom.toMonoidHom e.permCongrHom.injective δ).symm
  · intro i j
    change M (e (δ (e.symm i))) (e (δ (e.symm j))) = M i j
    rw [← he, hδ, he, e.apply_symm_apply, e.apply_symm_apply]

private lemma orderA (σ : Equiv.Perm (Fin n)) (hσ : σ ≠ 1)
    (h : ∀ i j, CartanMatrix.A n (σ i) (σ j) = CartanMatrix.A n i j) :
    2 ≤ n ∧ orderOf σ = 2 := by
  have hstep (j : ℕ) (hj : j + 1 < n) :
      (σ ⟨j, by omega⟩).val + 1 = (σ ⟨j + 1, hj⟩).val ∨
      (σ ⟨j + 1, hj⟩).val + 1 = (σ ⟨j, by omega⟩).val := by
    have he := h ⟨j, by omega⟩ ⟨j + 1, hj⟩
    by_contra hadj
    have hne : (⟨j, by omega⟩ : Fin n) ≠ ⟨j + 1, hj⟩ := by simp [Fin.ext_iff]
    simp [CartanMatrix.A, hne, σ.injective.ne hne, hadj] at he
  rcases RootDatumPathWeights.walk_eq_id_or_rev σ σ.injective hstep with hf | hr
  · exact (hσ (Equiv.ext fun i => Fin.ext (hf i))).elim
  constructor
  · by_contra hn
    exact hσ (Equiv.ext fun i => Fin.ext (show (σ i).val = i.val by omega))
  · apply orderOf_eq_prime _ hσ
    apply Equiv.ext
    intro i
    rw [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    apply Fin.ext
    rw [hr, hr]
    omega

/-- Once the center is fixed, only the images of the three leaves remain to be checked. -/
private lemma orderD4 (σ : Equiv.Perm (Fin 4)) (hσ : σ ≠ 1)
    (h : ∀ i j, CartanMatrix.D 4 (σ i) (σ j) = CartanMatrix.D 4 i j) :
    orderOf σ = 2 ∨ orderOf σ = 3 := by
  have hc : σ 1 = 1 := CartanDNumbering.fixes_center (by decide) σ h
  have cases4 : ∀ a b c : Fin 4, a ≠ 1 → b ≠ 1 → c ≠ 1 → a ≠ b → a ≠ c → b ≠ c →
      let f : Fin 4 → Fin 4 := ![a, 1, b, c]
      (∀ i, f (f i) = i) ∨ (∀ i, f (f (f i)) = i) := by decide
  have h1 (i : Fin 4) (hi : i ≠ 1) : σ i ≠ 1 := hc ▸ σ.injective.ne hi
  have he := cases4 (σ 0) (σ 2) (σ 3) (h1 _ (by decide)) (h1 _ (by decide)) (h1 _ (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
  have hv : (![σ 0, 1, σ 2, σ 3] : Fin 4 → Fin 4) = σ := by
    funext i
    fin_cases i <;> first | rfl | exact hc.symm
  dsimp only at he
  rw [hv] at he
  rcases he with h2 | h3
  · left
    apply orderOf_eq_prime _ hσ
    rw [pow_two]
    exact Equiv.ext h2
  · right
    apply orderOf_eq_prime _ hσ
    rw [pow_succ, pow_two]
    exact Equiv.ext h3

private lemma orderD (hn : 4 ≤ n) (σ : Equiv.Perm (Fin n)) (hσ : σ ≠ 1)
    (h : ∀ i j, CartanMatrix.D n (σ i) (σ j) = CartanMatrix.D n i j) :
    orderOf σ = 2 ∨ (n = 4 ∧ orderOf σ = 3) := by
  by_cases hn' : n = 4
  · subst n
    simpa using orderD4 σ hσ h
  left
  rcases CartanDNumbering.eq_id_or_forkSwap_of_preserves (by omega) σ h with hf | hs
  · exact (hσ (Equiv.ext hf)).elim
  apply orderOf_eq_prime _ hσ
  rw [pow_two]
  apply Equiv.ext
  intro i
  rw [Equiv.Perm.mul_apply, hs, hs, Equiv.Perm.one_apply, CartanDNumbering.forkSwap,
    Equiv.swap_apply_self]

private lemma orderE (σ : Equiv.Perm (Fin 6)) (hσ : σ ≠ 1)
    (h : ∀ i j, CartanMatrix.E 6 (σ i) (σ j) = CartanMatrix.E 6 i j) : orderOf σ = 2 := by
  rcases CartanE6Root.eq_id_or_symmetry_of_preserves σ h with hf | hs
  · exact (hσ (Equiv.ext hf)).elim
  apply orderOf_eq_prime _ hσ
  rw [pow_two]
  apply Equiv.ext
  intro i
  rw [Equiv.Perm.mul_apply, hs, hs, Equiv.Perm.one_apply]
  fin_cases i <;> rfl

end Symmetries

private lemma analyzeDiagram {I : Type} {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    {C : I → I → ℤ} {δ : Equiv.Perm I} (hne : δ ≠ 1) (hδ : ∀ i j, C (δ i) (δ j) = C i j)
    (h : Diagram C M) :
    Nat.card I = n ∧ (∃ e : I ≃ Fin n, ∀ i j, C (e.symm i) (e.symm j) = M i j) ∧
      ∃ σ : Equiv.Perm (Fin n), σ ≠ 1 ∧ orderOf δ = orderOf σ ∧
        (∀ i j, M (σ i) (σ j) = M i j) := by
  obtain ⟨e, he⟩ := h
  refine ⟨(Nat.card_congr e).trans (Nat.card_fin n), ⟨e, ?_⟩, numbered (C := C) e he hne hδ⟩
  intro i j
  simpa using he (e.symm i) (e.symm j)

private lemma dimensionA {I : Type} {n roots order : ℕ} {C : I → I → ℤ}
    (h : Diagram C (CartanMatrix.A n)) (hn : 2 ≤ n) (ho : order = 2)
    (hr : roots = (n + 1) * (n + 1) - (n + 1)) :
    ∃ H : Shape, HasShape C order H ∧ roots + n = H.dim := by
  have hd : roots + n = (n + 1)^2 - 1 := by
    have : n + 1 ≤ (n + 1) * (n + 1) := by nlinarith
    rw [pow_two]
    omega
  by_cases he : n % 2 = 0
  · let m := n / 2
    have hm : n = 2 * m := by dsimp [m]; omega
    exact ⟨.evenA m, ⟨by omega, hm ▸ h, ho⟩, hd.trans (by rw [hm]; rfl)⟩
  · let m := n / 2 + 1
    have hm : n = 2 * m - 1 := by dsimp [m]; omega
    refine ⟨.oddA m, ⟨by omega, hm ▸ h, ho⟩, hd.trans ?_⟩
    rw [show n + 1 = 2 * m by omega, mul_pow]
    rfl

private lemma dimensionD (n : ℕ) (hn : 4 ≤ n) :
    (n * n - n) * 2 + n = n * (2 * n - 1) := by
  rw [Nat.sub_mul, Nat.mul_sub, mul_one, show n * (2 * n) = n * n * 2 by ring]
  have : n ≤ n * n := by nlinarith
  omega

end DescentGeometry

/-- The nonidentity first return on a connected finite reduced root datum
has one of the five diagram and order combinations with the stated dimension. -/
theorem descentShape : DescentShapeStatement := by
  classical
  intro J X Y _ _ _ _ _ Q _ b δ hc hne hδ
  let C := fun i j : b.support => Q.pairing i.val j.val
  have : Nonempty b.support := by
    by_contra! h
    exact hne (Equiv.ext fun i => isEmptyElim i)
  have classify := finiteCartanClassification b.support (Matrix.of C)
    (finiteCartan b) (indecomposable b hc)
  have analyze {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} (h : Diagram C M) :=
    analyzeDiagram (C := C) hne hδ h
  have exclude {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} (h : Diagram C M)
      (rigid : ∀ f : Fin n → Fin n, (∀ i j, M (f i) (f j) = M i j) → ∀ i, f i = i) : False := by
    obtain ⟨_, _, σ, hσ, _, hs⟩ := analyze h
    exact hσ (Equiv.ext (rigid σ hs))
  rcases classify with ⟨n, hn, h⟩ | ⟨n, hn, h⟩ | ⟨n, hn, h⟩ | ⟨n, hn, h⟩ | h | h | h | h | h
  · obtain ⟨hr, ⟨e, he⟩, σ, hσ, ho, hs⟩ := analyze h
    obtain ⟨hn', ho'⟩ := orderA σ hσ hs
    rw [hr]
    exact dimensionA (C := C) h hn' (ho.trans ho') (countA b e hn he)
  · exact (exclude h (CartanBNumbering.rigid hn)).elim
  · exact (exclude h (CartanCNumbering.rigid hn)).elim
  · obtain ⟨hr, ⟨e, he⟩, σ, hσ, ho, hs⟩ := analyze h
    have hdim : Nat.card J + Nat.card b.support = n * (2 * n - 1) := by
      rw [hr, countD b e hn he, dimensionD n hn]
    rcases orderD hn σ hσ hs with h2 | ⟨rfl, h3⟩
    · exact ⟨.orthogonal n, ⟨hn, h, ho.trans h2⟩, hdim⟩
    · exact ⟨.triality, ⟨h, ho.trans h3⟩, hdim⟩
  · obtain ⟨hr, ⟨e, he⟩, σ, hσ, ho, hs⟩ := analyze h
    obtain ⟨f, _⟩ := CartanE6Root.exists_signedRootEquiv Q b e he
    refine ⟨.exceptional, ⟨h, ho.trans (orderE σ hσ hs)⟩, ?_⟩
    rw [hr, ← Nat.card_congr f]
    simp [Shape.dim]
  · exact (exclude h CartanE7Root.rigid).elim
  · exact (exclude h CartanENumbering.rigid_eight).elim
  · exact (exclude h CartanF4Root.rigid).elim
  · exact (exclude h CartanG2Numbering.rigid).elim

end Langlands.Stabilization.Descent
