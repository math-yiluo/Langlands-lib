import Langlands.Group.CoxeterOfExchange
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Mathlib.LinearAlgebra.RootSystem.Reduced
import Mathlib.Data.Set.Card

/-!
# The Weyl group of a reduced crystallographic root pairing with a base

Let `P` be a finite, reduced, crystallographic root pairing over a domain of characteristic
zero, and let `b` be a base of `P` in the sense of Mathlib (`RootPairing.Base`). We show that the
Weyl group of `P` is a Coxeter group on the reflections in the simple roots, whose length is
the number of positive roots made negative. The proof supplies the exchange data of
`Langlands.Group.exists_coxeterSystem_of_exchange`; the same data give Matsumoto's theorem in the
form `Langlands.Group.wordProd_eq_of_exchange_of_braid`.

We also record how an automorphism of the root pairing conjugates the Weyl group
(`weylConj`), that an automorphism permuting the simple roots preserves positivity and length
(`isPos_indexEquiv_iff`, `len_weylConj`), and that a root is positive exactly when it, or
equivalently its coroot, is a sum of simple roots, respectively simple coroots
(`isPos_iff_root_mem_closure`, `isPos_iff_coroot_mem_closure`).
-/

namespace Langlands.Group.RootBase

open Set Function

section Weyl

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-- Elements of the Weyl group with the same action on weights are equal. -/
theorem weyl_ext {g h : P.weylGroup} (H : ∀ m : M, g • m = h • m) : g = h := by
  apply Subtype.ext
  apply RootPairing.Equiv.weightHom_injective P
  ext m
  exact H m

theorem ofIdx_smul (i : ι) (m : M) :
    RootPairing.weylGroup.ofIdx P i • m = P.reflection i m :=
  rfl

theorem ofIdx_mul_self (i : ι) :
    RootPairing.weylGroup.ofIdx P i * RootPairing.weylGroup.ofIdx P i = 1 :=
  weyl_ext P fun m => by rw [mul_smul, ofIdx_smul, ofIdx_smul, one_smul, P.reflection_same]

theorem ofIdx_inv (i : ι) :
    (RootPairing.weylGroup.ofIdx P i)⁻¹ = RootPairing.weylGroup.ofIdx P i :=
  inv_eq_of_mul_eq_one_right (ofIdx_mul_self P i)

theorem weylGroupToPerm_ofIdx (i : ι) :
    P.weylGroupToPerm (RootPairing.weylGroup.ofIdx P i) = P.reflectionPerm i :=
  rfl

/-- Conjugating the reflection in a root by an element of the Weyl group gives the reflection in
the image root. -/
theorem conj_ofIdx (u : P.weylGroup) (i : ι) :
    u * RootPairing.weylGroup.ofIdx P i * u⁻¹ =
      RootPairing.weylGroup.ofIdx P (P.weylGroupToPerm u i) := by
  refine weyl_ext P fun m => ?_
  rw [mul_smul, mul_smul, ofIdx_smul, ofIdx_smul]
  have h1 : u • P.reflection i (u⁻¹ • m) =
      P.reflection ((u : RootPairing.Aut P).indexEquiv i) (u • u⁻¹ • m) :=
    RootPairing.Equiv.weightEquiv_reflection (u : RootPairing.Aut P) i (u⁻¹ • m)
  rw [h1, smul_inv_smul]
  rfl

/-- The reflections in a root and in its negative agree. -/
theorem ofIdx_reflectionPerm_self (i : ι) :
    RootPairing.weylGroup.ofIdx P (P.reflectionPerm i i) = RootPairing.weylGroup.ofIdx P i := by
  have h := conj_ofIdx P (RootPairing.weylGroup.ofIdx P i) i
  rw [weylGroupToPerm_ofIdx, ofIdx_inv, ofIdx_mul_self, one_mul] at h
  exact h.symm

/-- The Weyl group commutes with negation of roots. -/
theorem weylGroupToPerm_reflectionPerm_self (w : P.weylGroup) (i : ι) :
    P.weylGroupToPerm w (P.reflectionPerm i i) =
      P.reflectionPerm (P.weylGroupToPerm w i) (P.weylGroupToPerm w i) := by
  apply P.root.injective
  rw [← RootPairing.weylGroup_apply_root, P.root_reflectionPerm, P.root_reflectionPerm,
    P.reflection_apply_self, P.reflection_apply_self, smul_neg, RootPairing.weylGroup_apply_root]

end Weyl

section Base

variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [Finite ι]
  [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

omit [Finite ι] [P.IsCrystallographic] [P.IsReduced] [IsDomain R] in
theorem isPos_reflectionPerm_self_iff (i : ι) :
    b.IsPos (P.reflectionPerm i i) ↔ ¬ b.IsPos i := by
  let := P.indexNeg
  exact RootPairing.Base.IsPos.neg_iff_not b i

/-- The reflection in a simple root `α` permutes the positive roots other than `α`. -/
theorem isPos_reflectionPerm_iff {i j : ι} (hj : j ∈ b.support) (hij : i ≠ j)
    (hji : P.reflectionPerm j i ≠ j) : b.IsPos (P.reflectionPerm j i) ↔ b.IsPos i := by
  refine ⟨fun h => ?_, fun h => h.reflectionPerm hj hij⟩
  have := h.reflectionPerm hj hji
  rwa [P.reflectionPerm_self] at this

/-- A positive root made negative by a simple reflection is that simple root. -/
theorem eq_of_isPos_of_not_isPos_reflectionPerm {i j : ι} (hj : j ∈ b.support)
    (hi : b.IsPos i) (hji : ¬ b.IsPos (P.reflectionPerm j i)) : i = j := by
  by_contra hij
  exact hji (hi.reflectionPerm hj hij)

/-- The inversion set of `w`: the positive roots made negative by `w`. -/
def invSet (w : P.weylGroup) : Set ι :=
  {i | b.IsPos i ∧ ¬ b.IsPos (P.weylGroupToPerm w i)}

/-- The length of `w`: the number of positive roots made negative by `w`. -/
noncomputable def len (w : P.weylGroup) : ℕ := (invSet b w).ncard

omit [P.IsCrystallographic] [P.IsReduced] [IsDomain R] in
theorem len_one : len b 1 = 0 := by
  rw [len, ncard_eq_zero]
  ext i
  simp only [invSet, map_one, Equiv.Perm.coe_one, id_eq, mem_ofPred_eq, mem_empty_iff_false,
    iff_false, not_and, not_not]
  exact id

theorem invSet_mul_diff (w : P.weylGroup) {a : ι} (ha : a ∈ b.support) :
    invSet b (w * RootPairing.weylGroup.ofIdx P a) \ {a} =
      P.reflectionPerm a ⁻¹' (invSet b w \ {a}) := by
  ext i
  simp only [invSet, mem_sdiff, mem_singleton_iff, mem_preimage, mem_ofPred_eq, map_mul,
    Equiv.Perm.mul_apply, weylGroupToPerm_ofIdx]
  by_cases hia : i = a
  · subst hia
    simp [isPos_reflectionPerm_self_iff, RootPairing.Base.isPos_of_mem_support ha]
  by_cases hsa : P.reflectionPerm a i = a
  · have hi : i = P.reflectionPerm a a := by
      calc i = P.reflectionPerm a (P.reflectionPerm a i) := (P.reflectionPerm_self a i).symm
        _ = P.reflectionPerm a a := by rw [hsa]
    have hneg : ¬ b.IsPos i := by
      rw [hi, isPos_reflectionPerm_self_iff]
      exact not_not.mpr (RootPairing.Base.isPos_of_mem_support ha)
    simp [hneg, hsa]
  rw [isPos_reflectionPerm_iff b ha hia hsa]
  tauto

theorem len_mul_ofIdx (w : P.weylGroup) {a : ι} (ha : a ∈ b.support) :
    (b.IsPos (P.weylGroupToPerm w a) →
      len b (w * RootPairing.weylGroup.ofIdx P a) = len b w + 1) ∧
    (¬ b.IsPos (P.weylGroupToPerm w a) →
      len b (w * RootPairing.weylGroup.ofIdx P a) + 1 = len b w) := by
  have hsd : (invSet b (w * RootPairing.weylGroup.ofIdx P a) \ {a}).ncard =
      (invSet b w \ {a}).ncard := by
    rw [invSet_mul_diff b w ha]
    exact ncard_preimage_of_injective_subset_range (P.reflectionPerm a).injective
      (by simp)
  have hsm : P.weylGroupToPerm (w * RootPairing.weylGroup.ofIdx P a) a =
      P.reflectionPerm (P.weylGroupToPerm w a) (P.weylGroupToPerm w a) := by
    rw [map_mul, Equiv.Perm.mul_apply, weylGroupToPerm_ofIdx,
      weylGroupToPerm_reflectionPerm_self]
  have hpa := RootPairing.Base.isPos_of_mem_support ha
  constructor
  · intro hpos
    have h1 : a ∈ invSet b (w * RootPairing.weylGroup.ofIdx P a) :=
      ⟨hpa, by rw [hsm, isPos_reflectionPerm_self_iff, not_not]; exact hpos⟩
    have h2 : a ∉ invSet b w := fun h => h.2 hpos
    rw [len, len, ← ncard_sdiff_singleton_add_one h1, hsd, sdiff_singleton_eq_self h2]
  · intro hneg
    have h1 : a ∉ invSet b (w * RootPairing.weylGroup.ofIdx P a) := fun h => by
      have := h.2
      rw [hsm, isPos_reflectionPerm_self_iff, not_not] at this
      exact hneg this
    have h2 : a ∈ invSet b w := ⟨hpa, hneg⟩
    rw [len, len, ← ncard_sdiff_singleton_add_one h2, ← hsd, sdiff_singleton_eq_self h1]

/-- The reflection in the simple root `a`, indexed by the base. -/
abbrev simple (a : b.support) : P.weylGroup :=
  RootPairing.weylGroup.ofIdx P (a : ι)

theorem len_mul_simple (w : P.weylGroup) (a : b.support) :
    len b (w * simple b a) = len b w + 1 ∨ len b (w * simple b a) + 1 = len b w := by
  by_cases h : b.IsPos (P.weylGroupToPerm w a)
  · exact Or.inl ((len_mul_ofIdx b w a.2).1 h)
  · exact Or.inr ((len_mul_ofIdx b w a.2).2 h)

theorem len_lt_len_mul_simple_iff (w : P.weylGroup) (a : b.support) :
    len b w < len b (w * simple b a) ↔ b.IsPos (P.weylGroupToPerm w a) := by
  constructor
  · intro hlt
    by_contra h
    have := (len_mul_ofIdx b w a.2).2 h
    change len b (w * simple b a) + 1 = len b w at this
    omega
  · intro h
    have := (len_mul_ofIdx b w a.2).1 h
    change len b (w * simple b a) = len b w + 1 at this
    omega

/-- The exchange property for the inversion count. -/
theorem exchange (x : List b.support) (a : b.support)
    (hneg : ¬ b.IsPos (P.weylGroupToPerm (x.map (simple b)).prod a)) :
    ∃ k < x.length, (x.map (simple b)).prod * simple b a =
      ((x.eraseIdx k).map (simple b)).prod := by
  induction x with
  | nil =>
    simp only [List.map_nil, List.prod_nil, map_one, Equiv.Perm.coe_one, id_eq] at hneg
    exact absurd (RootPairing.Base.isPos_of_mem_support a.2) hneg
  | cons c x ih =>
    set u := (x.map (simple b)).prod with hu
    have hprod : ((c :: x).map (simple b)).prod = simple b c * u := by simp [hu]
    rw [hprod] at hneg ⊢
    by_cases h : b.IsPos (P.weylGroupToPerm u a)
    · rw [map_mul, Equiv.Perm.mul_apply, weylGroupToPerm_ofIdx] at hneg
      have hc : P.weylGroupToPerm u a = c := eq_of_isPos_of_not_isPos_reflectionPerm b c.2 h hneg
      have hconj : u * simple b a = simple b c * u := by
        show u * RootPairing.weylGroup.ofIdx P a = RootPairing.weylGroup.ofIdx P c * u
        have := conj_ofIdx P u a
        rw [hc] at this
        rw [← this, inv_mul_cancel_right]
      refine ⟨0, by simp, ?_⟩
      rw [List.eraseIdx_cons_zero, mul_assoc, hconj, ← mul_assoc, ofIdx_mul_self, one_mul]
    · obtain ⟨k, hk, he⟩ := ih h
      refine ⟨k + 1, by simpa using hk, ?_⟩
      rw [List.eraseIdx_cons_succ, List.map_cons, List.prod_cons, mul_assoc, he]

omit [Finite ι] [P.IsCrystallographic] [P.IsReduced] [IsDomain R] [CharZero R] in
/-- The reflections in distinct simple roots are distinct. -/
theorem simple_injective [Finite ι] [P.IsCrystallographic] [P.IsReduced] [IsDomain R]
    [CharZero R] : Injective (simple b) := by
  intro a c h
  have hp : P.reflectionPerm a = P.reflectionPerm c := by
    have := congrArg P.weylGroupToPerm h
    simpa only [simple, weylGroupToPerm_ofIdx] using this
  by_contra hac
  have hac' : (a : ι) ≠ c := fun h' => hac (Subtype.ext h')
  have h1 := (RootPairing.Base.isPos_of_mem_support a.2).reflectionPerm c.2 hac'
  rw [← hp, isPos_reflectionPerm_self_iff] at h1
  exact h1 (RootPairing.Base.isPos_of_mem_support a.2)

/-- Every reflection is a product of simple reflections. -/
theorem exists_list_ofIdx (i : ι) :
    ∃ x : List b.support, (x.map (simple b)).prod = RootPairing.weylGroup.ofIdx P i := by
  refine RootPairing.Base.induction_reflect (b := b)
    (p := fun i => ∃ x : List b.support,
      (x.map (simple b)).prod = RootPairing.weylGroup.ofIdx P i) i (fun i ⟨x, hx⟩ => ⟨x, ?_⟩)
    (fun i hi => ⟨[⟨i, hi⟩], by simp⟩) (fun i j ⟨x, hx⟩ hj => ⟨⟨j, hj⟩ :: x ++ [⟨j, hj⟩], ?_⟩)
  · rw [hx, ofIdx_reflectionPerm_self]
  · have := conj_ofIdx P (RootPairing.weylGroup.ofIdx P j) i
    rw [ofIdx_inv, weylGroupToPerm_ofIdx] at this
    rw [← this, List.map_append, List.prod_append, List.map_cons, List.prod_cons, hx]
    simp

/-- The simple reflections generate the Weyl group. -/
theorem exists_list_prod (w : P.weylGroup) :
    ∃ x : List b.support, (x.map (simple b)).prod = w := by
  obtain ⟨w, hw⟩ := w
  induction hw using RootPairing.weylGroup.induction with
  | mem i =>
    obtain ⟨x, hx⟩ := exists_list_ofIdx b i
    exact ⟨x, hx⟩
  | one => exact ⟨[], rfl⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨l₁, h₁⟩ := ihx
    obtain ⟨l₂, h₂⟩ := ihy
    refine ⟨l₁ ++ l₂, ?_⟩
    rw [List.map_append, List.prod_append, h₁, h₂]
    rfl

theorem exchange' (x : List b.support) (a : b.support)
    (h : len b ((x.map (simple b)).prod * simple b a) < len b (x.map (simple b)).prod) :
    ∃ k < x.length, (x.map (simple b)).prod * simple b a =
      ((x.eraseIdx k).map (simple b)).prod := by
  apply exchange b x a
  intro hpos
  have := (len_mul_ofIdx b (x.map (simple b)).prod a.2).1 hpos
  simp only [simple] at h
  omega

/-- **The Weyl group is a Coxeter group** on the reflections in the simple roots of a base, with
Coxeter matrix the orders of the products of two simple reflections and length the number of
positive roots made negative. -/
theorem exists_coxeterSystem :
    ∃ (Mx : CoxeterMatrix b.support) (cs : CoxeterSystem Mx P.weylGroup),
      (∀ a c, Mx a c = orderOf (simple b a * simple b c)) ∧ (∀ a, cs.simple a = simple b a) ∧
        ∀ w, cs.length w = len b w :=
  exists_coxeterSystem_of_exchange (simple b) (len b) (fun a => ofIdx_mul_self P a)
    (simple_injective b) (len_one b) (len_mul_simple b) (exchange' b) (exists_list_prod b)

/-- The length of a word bounds the length of its product. -/
theorem len_le_length (x : List b.support) : len b (x.map (simple b)).prod ≤ x.length := by
  obtain ⟨Mx, cs, -, hs, hl⟩ := exists_coxeterSystem b
  have : cs.wordProd x = (x.map (simple b)).prod := by
    simp [CoxeterSystem.wordProd, show cs.simple = simple b from funext hs]
  rw [← hl, ← this]
  exact cs.length_wordProd_le x

/-- Every element is the product of a word whose length is its length. -/
theorem exists_list_length_eq (w : P.weylGroup) :
    ∃ x : List b.support, (x.map (simple b)).prod = w ∧ x.length = len b w := by
  obtain ⟨Mx, cs, -, hs, hl⟩ := exists_coxeterSystem b
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  refine ⟨ω, ?_, ?_⟩
  · simp [CoxeterSystem.wordProd, show cs.simple = simple b from funext hs]
  · rw [← hl, hω.eq]

/-- A word is of minimal length among the words with its product exactly when its length is the
length of its product. -/
theorem minimal_iff (x : List b.support) :
    (∀ y : List b.support, (y.map (simple b)).prod = (x.map (simple b)).prod →
      x.length ≤ y.length) ↔ x.length = len b (x.map (simple b)).prod := by
  constructor
  · intro h
    obtain ⟨y, hy, hl⟩ := exists_list_length_eq b (x.map (simple b)).prod
    exact le_antisymm (hl ▸ h y hy) (len_le_length b x)
  · intro h y hy
    rw [h, ← hy]
    exact len_le_length b y

/-- **Matsumoto's theorem.** Two words of minimal length with the same product in the Weyl group
have the same product in any monoid whose elements indexed by the simple roots satisfy the braid
relations. -/
theorem prod_map_eq_of_braid {Mon : Type*} [Monoid Mon] {target : b.support → Mon}
    (braid : SatisfiesBraidRelations (simple b) target) {x y : List b.support}
    (hx : x.length = len b (x.map (simple b)).prod) (hy : y.length = len b (y.map (simple b)).prod)
    (hxy : (x.map (simple b)).prod = (y.map (simple b)).prod) :
    (x.map target).prod = (y.map target).prod :=
  wordProd_eq_of_exchange_of_braid (simple b) (len b) (fun a => ofIdx_mul_self P a)
    (simple_injective b) (len_one b) (len_mul_simple b) (exchange' b) (exists_list_prod b) braid
    hx.symm hy.symm hxy

end Base

section Automorphism

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-- Conjugating the reflection in a root by an automorphism of the root pairing gives the
reflection in the transported root. -/
theorem conj_reflection (g : RootPairing.Aut P) (i : ι) :
    g * RootPairing.Equiv.reflection P i * g⁻¹ =
      RootPairing.Equiv.reflection P (g.indexEquiv i) := by
  apply RootPairing.Equiv.weightHom_injective P
  ext m
  change g.weightEquiv (P.reflection i ((g⁻¹).weightEquiv m)) = P.reflection (g.indexEquiv i) m
  rw [RootPairing.Equiv.weightEquiv_reflection, RootPairing.Equiv.weightEquiv_inv]
  exact congrArg _ (g.weightEquiv.apply_symm_apply m)

/-- Automorphisms of the root pairing intertwine the reflection permutations of the roots. -/
theorem indexEquiv_reflectionPerm (g : RootPairing.Aut P) (i k : ι) :
    g.indexEquiv (P.reflectionPerm i k) =
      P.reflectionPerm (g.indexEquiv i) (g.indexEquiv k) := by
  have h := congrArg (fun e : RootPairing.Aut P => e.indexEquiv (g.indexEquiv k))
    (conj_reflection P g i)
  change g.indexEquiv (P.reflectionPerm i ((g⁻¹).indexEquiv (g.indexEquiv k))) =
    P.reflectionPerm (g.indexEquiv i) (g.indexEquiv k) at h
  rwa [RootPairing.Equiv.indexEquiv_inv, RootPairing.Equiv.indexHom_apply,
    Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h

theorem conj_mem_weylGroup (g : RootPairing.Aut P) {ω : RootPairing.Aut P}
    (hω : ω ∈ P.weylGroup) : g * ω * g⁻¹ ∈ P.weylGroup := by
  induction hω using RootPairing.weylGroup.induction with
  | mem i =>
    rw [conj_reflection]
    exact P.reflection_mem_weylGroup _
  | one => simp
  | mul x y _ _ hx hy =>
    have e : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by group
    rw [e]
    exact P.weylGroup.mul_mem hx hy

/-- Conjugation of the Weyl group by an automorphism of the root pairing. -/
noncomputable def weylConj (g : RootPairing.Aut P) : P.weylGroup →* P.weylGroup where
  toFun ω := ⟨g * ω * g⁻¹, conj_mem_weylGroup P g ω.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' ω ω' := Subtype.ext (by simp only [Subgroup.coe_mul]; group)

theorem coe_weylConj (g : RootPairing.Aut P) (ω : P.weylGroup) :
    (weylConj P g ω : RootPairing.Aut P) = g * ω * g⁻¹ :=
  rfl

theorem weylConj_ofIdx (g : RootPairing.Aut P) (i : ι) :
    weylConj P g (RootPairing.weylGroup.ofIdx P i) =
      RootPairing.weylGroup.ofIdx P (g.indexEquiv i) :=
  Subtype.ext (conj_reflection P g i)

theorem weylGroupToPerm_weylConj (g : RootPairing.Aut P) (ω : P.weylGroup) (k : ι) :
    P.weylGroupToPerm (weylConj P g ω) k =
      g.indexEquiv (P.weylGroupToPerm ω (g.indexEquiv.symm k)) :=
  rfl

end Automorphism

section Positivity

variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [Finite ι]
  [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-- An injective map of indices into a second root pairing with a base that sends simple roots to
simple roots and intertwines the reflections in simple roots preserves positivity. -/
theorem isPos_map {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂]
    [Module R N₂] {Q : RootPairing ι₂ R M₂ N₂} [Finite ι₂] [Q.IsCrystallographic] [Q.IsReduced]
    (b₂ : Q.Base) {e : ι → ι₂} (he : Injective e) (hs : ∀ a ∈ b.support, e a ∈ b₂.support)
    (hr : ∀ a ∈ b.support, ∀ k, e (P.reflectionPerm a k) = Q.reflectionPerm (e a) (e k))
    {i : ι} (hi : b.IsPos i) : b₂.IsPos (e i) := by
  refine RootPairing.Base.IsPos.induction_on_reflect (b := b) hi
    (p := fun i => b.IsPos i → b₂.IsPos (e i))
    (fun a ha _ => RootPairing.Base.isPos_of_mem_support (hs a ha)) ?_ hi
  intro k a ih ha hpos
  by_cases h1 : P.reflectionPerm a k = a
  · rw [h1]
    exact RootPairing.Base.isPos_of_mem_support (hs a ha)
  by_cases h2 : k = a
  · subst h2
    exact absurd (RootPairing.Base.isPos_of_mem_support ha)
      ((isPos_reflectionPerm_self_iff b k).mp hpos)
  · rw [hr a ha k]
    exact (ih ((isPos_reflectionPerm_iff b ha h2 h1).mp hpos)).reflectionPerm (hs a ha)
      (he.ne h2)

/-- An automorphism of the root pairing that permutes the simple roots preserves positivity. -/
theorem isPos_indexEquiv_iff (g : RootPairing.Aut P)
    (hg : ∀ a ∈ b.support, g.indexEquiv a ∈ b.support) (k : ι) :
    b.IsPos (g.indexEquiv k) ↔ b.IsPos k := by
  have hpos : ∀ {k}, b.IsPos k → b.IsPos (g.indexEquiv k) := fun hk =>
    isPos_map b b g.indexEquiv.injective hg (fun a _ k => indexEquiv_reflectionPerm P g a k) hk
  refine ⟨fun h => ?_, hpos⟩
  by_contra hk
  have := hpos ((isPos_reflectionPerm_self_iff b k).mpr hk)
  rw [indexEquiv_reflectionPerm, isPos_reflectionPerm_self_iff] at this
  exact this h

/-- An automorphism permuting the simple roots preserves the length of Weyl elements. -/
theorem len_weylConj (g : RootPairing.Aut P) (hg : ∀ a ∈ b.support, g.indexEquiv a ∈ b.support)
    (ω : P.weylGroup) : len b (weylConj P g ω) = len b ω := by
  have e : invSet b (weylConj P g ω) = g.indexEquiv '' invSet b ω := by
    rw [Equiv.image_eq_preimage_symm]
    ext k
    simp only [invSet, mem_ofPred_eq, mem_preimage, weylGroupToPerm_weylConj,
      isPos_indexEquiv_iff b g hg]
    rw [← isPos_indexEquiv_iff b g hg (g.indexEquiv.symm k), Equiv.apply_symm_apply]
  rw [len, len, e, ncard_image_of_injective _ g.indexEquiv.injective]

omit [Finite ι] [IsDomain R] [P.IsCrystallographic] [P.IsReduced] in
/-- A root is positive exactly when it is a sum of simple roots. -/
theorem isPos_iff_root_mem_closure (k : ι) :
    b.IsPos k ↔ P.root k ∈ AddSubmonoid.closure (P.root '' b.support) := by
  classical
  have key : ∀ k, P.root k ∈ AddSubmonoid.closure (P.root '' b.support) → b.IsPos k := by
    intro k hk
    rw [← Finset.coe_image, AddSubmonoid.mem_closure_finset] at hk
    obtain ⟨f, -, hf⟩ := hk
    rw [Finset.sum_image fun i _ j _ h => P.root.injective h] at hf
    have hf' : P.root k = ∑ j ∈ b.support, ((f (P.root j) : ℕ) : ℤ) • P.root j := by
      rw [← hf]
      exact Finset.sum_congr rfl fun j _ => (natCast_zsmul _ _).symm
    rw [RootPairing.Base.isPos_iff', RootPairing.Base.height_eq_sum hf']
    exact Finset.sum_nonneg fun j _ => Int.natCast_nonneg _
  refine ⟨fun h => ?_, key k⟩
  rcases b.root_mem_or_neg_mem k with hk | hk
  · exact hk
  · let := P.indexNeg
    have := key (-k) (by simpa using hk)
    exact absurd h ((RootPairing.Base.IsPos.neg_iff_not b k).mp this)

/-- Positivity of roots and of coroots agree. -/
theorem isPos_flip_iff [Module.IsTorsionFree R M] [Module.IsTorsionFree R N] (k : ι) :
    b.flip.IsPos k ↔ b.IsPos k := by
  have hpos : ∀ {k}, b.IsPos k → b.flip.IsPos k := fun hk =>
    isPos_map (e := id) b b.flip injective_id (fun a ha => by simpa using ha)
      (fun a _ k => by simp) hk
  refine ⟨fun h => ?_, hpos⟩
  by_contra hk
  have := hpos ((isPos_reflectionPerm_self_iff b k).mpr hk)
  rw [← P.flip_reflectionPerm, isPos_reflectionPerm_self_iff] at this
  exact this h

/-- A root is positive exactly when its coroot is a sum of simple coroots. -/
theorem isPos_iff_coroot_mem_closure [Module.IsTorsionFree R M] [Module.IsTorsionFree R N]
    (k : ι) :
    b.IsPos k ↔ P.coroot k ∈ AddSubmonoid.closure (P.coroot '' b.support) := by
  rw [← isPos_flip_iff b k, isPos_iff_root_mem_closure b.flip k]
  rfl

end Positivity

end Langlands.Group.RootBase
