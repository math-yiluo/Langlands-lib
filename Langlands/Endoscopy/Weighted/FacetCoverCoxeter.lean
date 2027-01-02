import Langlands.Group.CoxeterLiftConjugacy
import Langlands.Group.RootBaseCoxeter
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Reflection representatives modulo a subgroup -/

namespace Langlands.Endoscopy.Weighted.Facet.CoverComparison

open Langlands.Group.RootBase Langlands.Group.CoxeterLift RootPairing.weylGroup

variable {ι X Y : Type*} [AddCommGroup X] [Module ℤ X] [AddCommGroup Y] [Module ℤ Y]
  {P : RootPairing ι ℤ X Y} [Finite ι] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
  {Q : Type*} [Group Q] (m : ι → Q)
  (hconj : ∀ i j, m i * m j * (m i)⁻¹ = m (P.reflectionPerm i j))

omit [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
include hconj in
private lemma neg_index (i : ι) : m (P.reflectionPerm i i) = m i := by
  rw [← hconj, mul_inv_cancel_right]

include b hconj in
private lemma simple_eq {i j : ι} (hj : j ∈ b.support) (e : ofIdx P i = ofIdx P j) :
    m i = m j := by
  have hp : P.reflectionPerm i = P.reflectionPerm j := congrArg P.weylGroupToPerm e
  by_cases hi : b.IsPos i
  · have he : i = j := eq_of_isPos_of_not_isPos_reflectionPerm b hj hi (by
      rw [← hp, isPos_reflectionPerm_self_iff]
      exact not_not.mpr hi)
    rw [he]
  · have he : P.reflectionPerm i i = j := eq_of_isPos_of_not_isPos_reflectionPerm b hj
      ((isPos_reflectionPerm_self_iff b i).mpr hi) (by rw [← hp, P.reflectionPerm_self]; exact hi)
    exact (neg_index m hconj i).symm.trans (congrArg m he)

omit [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
include hconj in
private lemma conj_pair_pow (i j : ι) (k : ℕ) (r : ι) :
    (m i * m j) ^ k * m r * ((m i * m j) ^ k)⁻¹ =
      m (P.weylGroupToPerm ((ofIdx P i * ofIdx P j) ^ k) r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      weylGroupToPerm_ofIdx, weylGroupToPerm_ofIdx, ← hconj, ← hconj, ← ih]
    simp only [mul_inv_rev, mul_assoc]

include hconj in
/-- Involutions conjugating according to the root reflections give a homomorphism
from the Weyl group, with the prescribed image at every root. -/
theorem weylLift (b : P.Base) (hinv : ∀ i, m i * m i = 1) :
    ∃ f : P.weylGroup →* Q, ∀ i, f (ofIdx P i) = m i := by
  obtain ⟨M, cs, hm, hs, -⟩ := exists_coxeterSystem b
  have liftable : M.IsLiftable (fun a => m a) := by
    intro a c
    have hp : (ofIdx P a * ofIdx P c) ^ M a c = 1 := by
      rw [hm]; exact pow_orderOf_eq_one _
    obtain ⟨k, he | ho⟩ := Nat.even_or_odd' (M a c)
    · rw [he] at hp ⊢
      apply (conjugate_pow_eq_left_iff _ _ (hinv a) (hinv c) k).mp
      rw [conj_pair_pow m hconj]
      apply simple_eq b m hconj a.property
      rw [← conj_ofIdx]
      exact (conjugate_pow_eq_left_iff _ _ (ofIdx_mul_self P a) (ofIdx_mul_self P c) k).mpr hp
    · rw [ho] at hp ⊢
      apply (conjugate_pow_eq_right_iff _ _ (hinv a) (hinv c) k).mp
      rw [conj_pair_pow m hconj]
      apply simple_eq b m hconj c.property
      rw [← conj_ofIdx]
      exact (conjugate_pow_eq_right_iff _ _ (ofIdx_mul_self P a) (ofIdx_mul_self P c) k).mpr hp
  let f := cs.lift ⟨_, liftable⟩
  have hf (i : ι) (hi : i ∈ b.support) : f (ofIdx P i) = m i := by
    change f (simple b ⟨i, hi⟩) = _
    rw [← hs]; exact cs.lift_apply_simple liftable _
  refine ⟨f, fun i => b.induction_reflect (p := fun j => f (ofIdx P j) = m j) i
    (fun j h => ?_) hf (fun j k h hk => ?_)⟩
  · rw [ofIdx_reflectionPerm_self, neg_index m hconj, h]
  · rw [← weylGroupToPerm_ofIdx, ← conj_ofIdx, map_mul, map_mul, map_inv, hf k hk, h, hconj]
    rfl

variable {G : Type*} [Group G] (T : Subgroup G) (n : ι → G)

/-- Keep track of the Weyl word as the second component. -/
noncomputable def tracked (P : RootPairing ι ℤ X Y) : Subgroup (G × P.weylGroup) :=
  Subgroup.closure ({z | z.1 ∈ T ∧ z.2 = 1} ∪ Set.range (fun i => (n i, ofIdx P i)))

omit [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
theorem tracked_induction {p : G → P.weylGroup → Prop}
    (ht : ∀ t ∈ T, p t 1) (hn : ∀ i, p (n i) (ofIdx P i))
    (hm : ∀ g h w u, p g w → p h u → p (g * h) (w * u))
    (hi : ∀ g w, p g w → p g⁻¹ w⁻¹) {z : G × P.weylGroup} (hz : z ∈ tracked T n P) :
    p z.1 z.2 := by
  refine Subgroup.closure_induction (p := fun z _ => p z.1 z.2) ?_ (ht 1 T.one_mem)
    (fun _ _ _ _ => hm _ _ _ _) (fun _ _ => hi _ _) hz
  rintro z (⟨ht', he⟩ | ⟨i, rfl⟩)
  · exact he.symm ▸ ht z.1 ht'
  · exact hn i

include b in
/-- If the lifts normalize `T` and satisfy the reflection relations modulo `T`,
the kernel of the tracked Weyl action consists of elements of `T`. -/
theorem tracked_kernel (hn : ∀ i, n i ∈ Subgroup.normalizer T)
    (hs : ∀ i, n i * n i ∈ T)
    (hc : ∀ i j, n i * n j * (n i)⁻¹ * (n (P.reflectionPerm i j))⁻¹ ∈ T)
    {g : G} (hg : (g, (1 : P.weylGroup)) ∈ tracked T n P) : g ∈ T := by
  let N := Subgroup.normalizer (T : Set G)
  let f := QuotientGroup.mk' (T.subgroupOf N)
  let r : ι → N := fun i => ⟨n i, hn i⟩
  have ker (x : N) : f x = 1 ↔ x.val ∈ T := QuotientGroup.eq_one_iff x
  have hs' (i : ι) : f (r i) * f (r i) = 1 := by
    rw [← map_mul, ker]
    exact hs i
  have hc' (i j : ι) :
      f (r i) * f (r j) * (f (r i))⁻¹ = f (r (P.reflectionPerm i j)) := by
    rw [← mul_inv_eq_one, ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, ker]
    exact hc i j
  obtain ⟨l, hl⟩ := weylLift (fun i => f (r i)) hc' b hs'
  have hx : ∃ h : g ∈ N, f ⟨g, h⟩ = l 1 := by
    refine tracked_induction T n
      (p := fun x w => ∃ h : x ∈ N, f ⟨x, h⟩ = l w) ?_ ?_ ?_ ?_ hg
    · exact fun t h => ⟨T.le_normalizer h, ((ker _).mpr h).trans (map_one l).symm⟩
    · exact fun i => ⟨hn i, (hl i).symm⟩
    · rintro x y w u ⟨a, ha⟩ ⟨b', hb⟩
      refine ⟨N.mul_mem a b', ?_⟩
      rw [map_mul l, ← ha, ← hb, ← map_mul]; rfl
    · rintro x w ⟨a, ha⟩
      refine ⟨N.inv_mem a, ?_⟩
      rw [map_inv l, ← ha, ← map_inv]; rfl
  obtain ⟨h, e⟩ := hx
  exact (ker ⟨g, h⟩).mp (e.trans (map_one l))

variable {H A : Type*} [Group H] [Group A] (t : A →* G) (s : A →* H) (r : ι → H)

/-- A comparison obtained from a graph of pairs, with quotient map to the Weyl group. -/
structure Comparison (P : RootPairing ι ℤ X Y) (t : A →* G) (s : A →* H)
    (n : ι → G) (r : ι → H) where
  M : Subgroup G
  φ : M →* H
  q : M →* P.weylGroup
  surj : Function.Surjective q
  ker (x : M) : q x = 1 → ∃ a, t a = x.val ∧ s a = φ x
  tor (a : A) : ∃ x : M, x.val = t a ∧ φ x = s a ∧ q x = 1
  lift (i : ι) : ∃ x : M, x.val = n i ∧ φ x = r i ∧ q x = ofIdx P i
  induction {p : G → H → P.weylGroup → Prop}
      (ht : ∀ a, p (t a) (s a) 1) (hn : ∀ i, p (n i) (r i) (ofIdx P i))
      (hm : ∀ g h w g' h' w', p g h w → p g' h' w' → p (g * g') (h * h') (w * w'))
      (hi : ∀ g h w, p g h w → p g⁻¹ h⁻¹ w⁻¹) (x : M) : p x.val (φ x) (q x)

include b in
/-- A compatible family of pairs descends to a comparison if the first coordinates
detect the Weyl word and are injective on the torus. -/
theorem comparison_exists (ht : Function.Injective t)
    (hn : ∀ i, (n i, r i) ∈ Subgroup.normalizer (t.prod s).range)
    (hs : ∀ i, (n i, r i) * (n i, r i) ∈ (t.prod s).range)
    (hc : ∀ i j, (n i, r i) * (n j, r j) * (n i, r i)⁻¹ *
      (n (P.reflectionPerm i j), r (P.reflectionPerm i j))⁻¹ ∈ (t.prod s).range)
    (hw : ∀ z ∈ tracked (t.prod s).range (fun i => (n i, r i)) P,
      z.1.1 = 1 → z.2 = 1) : Nonempty (Comparison P t s n r) := by
  let S := tracked (t.prod s).range (fun i => (n i, r i)) P
  let f : S →* G := (MonoidHom.fst G H).comp ((MonoidHom.fst _ _).comp S.subtype)
  have mem {x : S} (he : x.val.2 = 1) : x.val.1 ∈ (t.prod s).range := by
    apply tracked_kernel b _ _ hn hs hc
    rw [← he]
    exact x.property
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_one f).mpr fun x hx => ?_
    have he := hw x.val x.property hx
    obtain ⟨a, ha⟩ := mem he
    have ha1 : a = 1 := ht ((congrArg Prod.fst ha).trans (hx.trans (map_one t).symm))
    rw [ha1, map_one] at ha
    exact Subtype.ext (Prod.ext ha.symm he)
  let e := (MonoidHom.ofInjective hf).symm
  let φ : f.range →* H := (MonoidHom.snd G H).comp
    ((MonoidHom.fst _ _).comp (S.subtype.comp e.toMonoidHom))
  let q : f.range →* P.weylGroup := (MonoidHom.snd _ _).comp (S.subtype.comp e.toMonoidHom)
  have rep (x : f.range) : (e x).val.1.1 = x.val := MonoidHom.apply_ofInjective_symm hf x
  have rep' (x : S) : ∃ y : f.range, y.val = x.val.1.1 ∧ φ y = x.val.1.2 ∧ q y = x.val.2 := by
    refine ⟨e.symm x, rfl, ?_⟩
    change (e (e.symm x)).val.1.2 = _ ∧ (e (e.symm x)).val.2 = _
    rw [e.apply_symm_apply]
    exact ⟨rfl, rfl⟩
  have lift (i : ι) : ∃ x : f.range, x.val = n i ∧ φ x = r i ∧ q x = ofIdx P i :=
    rep' ⟨((n i, r i), ofIdx P i), Subgroup.subset_closure (.inr ⟨i, rfl⟩)⟩
  refine ⟨⟨f.range, φ, q, ?_, ?_, ?_, lift, ?_⟩⟩
  · intro w
    obtain ⟨l, rfl⟩ := exists_list_prod b w
    change (l.map (simple b)).prod ∈ q.range
    apply Subgroup.list_prod_mem
    intro y hy
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hy
    obtain ⟨x, -, -, hx⟩ := lift a
    exact ⟨x, hx⟩
  · intro x hx
    obtain ⟨a, ha⟩ := mem (x := e x) hx
    exact ⟨a, (congrArg Prod.fst ha).trans (rep x), congrArg Prod.snd ha⟩
  · intro a
    exact rep' ⟨((t a, s a), 1), Subgroup.subset_closure (.inl ⟨⟨a, rfl⟩, rfl⟩)⟩
  · intro p h₁ h₂ h₃ h₄ x
    rw [← rep x]
    refine tracked_induction _ _ (p := fun z w => p z.1 z.2 w) ?_ h₂
      (fun _ _ _ _ => h₃ _ _ _ _ _ _) (fun _ _ => h₄ _ _ _) (e x).property
    rintro _ ⟨a, rfl⟩
    exact h₁ a

end Langlands.Endoscopy.Weighted.Facet.CoverComparison
