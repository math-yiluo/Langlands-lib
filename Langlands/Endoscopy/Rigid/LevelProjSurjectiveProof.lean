import Langlands.Endoscopy.Rigid.InnerTwistStatement
import Mathlib.CategoryTheory.CofilteredSystem

/-! # Surjectivity of the projections `u(K) → u_{E/F,n}(K)` (Kaletha 2016, §3.1)

The finite levels `u_{E/F,n}(K)` form an inverse system of finite nonempty sets indexed by the
directed set of levels; its transition maps (3.2) are surjective, so by König's lemma for
cofiltered systems of finite sets every element of a level lifts to a compatible family, that
is, to an element of `u(K)`.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

namespace Level

/-- The order on levels, `(N, n) ≤ (N', m)` when `N' ≤ N` and `n ∣ m`, is a preorder. -/
instance instPreorder : Preorder (Level F K) where
  toLE := inferInstance
  le_refl _ := ⟨le_rfl, dvd_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₂.1.trans h₁.1, h₁.2.trans h₂.2⟩

/-- Two levels `(N, n)` and `(N', n')` lie below `(N ⊓ N', lcm(n, n'))`. -/
instance instIsDirectedOrder : IsDirectedOrder (Level F K) where
  directed i j := ⟨⟨i.subgroup ⊓ j.subgroup, PNat.lcm i.order j.order⟩,
    ⟨fun _ hx => hx.1, PNat.dvd_iff.mp (PNat.dvd_lcm_left i.order j.order)⟩,
    ⟨fun _ hx => hx.2, PNat.dvd_iff.mp (PNat.dvd_lcm_right i.order j.order)⟩⟩

end Level

section Transition

variable [IsGalois F K] {i j k : Level F K}

omit [IsGalois F K] in
theorem quotMap_refl (h : i ≤ i) (a : i.Quot) : quotMap h a = a := by
  induction a using QuotientGroup.induction_on with
  | H τ => rfl

omit [IsGalois F K] in
theorem quotMap_quotMap (h₁ : i ≤ j) (h₂ : j ≤ k) (h₃ : i ≤ k) (c : k.Quot) :
    quotMap h₁ (quotMap h₂ c) = quotMap h₃ c := by
  induction c using QuotientGroup.induction_on with
  | H τ => rfl

omit [IsGalois F K] in
theorem quotMap_surjective (h : i ≤ j) : Function.Surjective (quotMap h) := fun a => by
  induction a using QuotientGroup.induction_on with
  | H τ => exact ⟨QuotientGroup.mk τ, rfl⟩

theorem transitionMaps_refl (h : i ≤ i) (f : LevelMaps i) : transitionMaps h f = f := by
  funext a
  have hfib : fibre h a = {a} := by
    ext b
    rw [mem_fibre, quotMap_refl, Finset.mem_singleton]
  rw [transitionMaps_apply, hfib, Finset.prod_singleton, Nat.div_self i.order.pos, pow_one]

/-- The transition maps (3.2) compose: the fibre of `Γ ⧸ N'' → Γ ⧸ N` over `a` is the disjoint
union of the fibres of `Γ ⧸ N'' → Γ ⧸ N'` over the points of the fibre of `Γ ⧸ N' → Γ ⧸ N`
over `a`, and `(l/m)(m/n) = l/n`. -/
theorem transitionMaps_transitionMaps (h₁ : i ≤ j) (h₂ : j ≤ k) (h₃ : i ≤ k)
    (f : LevelMaps k) : transitionMaps h₁ (transitionMaps h₂ f) = transitionMaps h₃ f := by
  classical
  funext a
  rw [transitionMaps_apply, transitionMaps_apply,
    ← Finset.prod_fiberwise_of_maps_to (s := fibre h₃ a) (t := fibre h₁ a) (g := quotMap h₂)
      (fun c hc => by rw [mem_fibre] at hc ⊢; rw [quotMap_quotMap h₁ h₂ h₃, hc])]
  refine Finset.prod_congr rfl fun b hb => ?_
  rw [transitionMaps_apply, ← Finset.prod_pow]
  have hfib : (fibre h₃ a).filter (fun c => quotMap h₂ c = b) = fibre h₂ b := by
    ext c
    rw [Finset.mem_filter, mem_fibre, mem_fibre, ← quotMap_quotMap h₁ h₂ h₃]
    rw [mem_fibre] at hb
    constructor
    · exact fun hc => hc.2
    · intro hc
      rw [hc]
      exact ⟨hb, rfl⟩
  have harith : (k.order : ℕ) / j.order * ((j.order : ℕ) / i.order) =
      (k.order : ℕ) / i.order := by
    refine (Nat.div_eq_of_eq_mul_left i.order.pos ?_).symm
    rw [mul_assoc, Nat.div_mul_cancel h₁.2, Nat.div_mul_cancel h₂.2]
  rw [hfib]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [← pow_mul, harith]

theorem transitionU_refl (h : i ≤ i) (x : LevelU i) : transitionU h x = x := by
  induction x using QuotientGroup.induction_on with
  | H f => exact congrArg QuotientGroup.mk (Subtype.ext (transitionMaps_refl h f.val))

theorem transitionU_transitionU (h₁ : i ≤ j) (h₂ : j ≤ k) (h₃ : i ≤ k) (x : LevelU k) :
    transitionU h₁ (transitionU h₂ x) = transitionU h₃ x := by
  induction x using QuotientGroup.induction_on with
  | H f =>
    exact congrArg QuotientGroup.mk (Subtype.ext (transitionMaps_transitionMaps h₁ h₂ h₃ f.val))

/-- Over a separably closed field of characteristic `0`, an `n`-th root of unity `g` has, for
`n ∣ m`, an `(m/n)`-th root, which is an `m`-th root of unity. -/
theorem exists_pow_div_eq [IsSepClosed K] [CharZero K] (g : Kˣ) {n m : ℕ} (hn : 0 < n)
    (hm : 0 < m) (hnm : n ∣ m) (hg : g ^ n = 1) :
    ∃ y : Kˣ, y ^ (m / n) = g ∧ y ^ m = 1 := by
  have : NeZero (m / n) := ⟨(Nat.div_pos (Nat.le_of_dvd hm hnm) hn).ne'⟩
  obtain ⟨z, hz⟩ := IsSepClosed.exists_pow_nat_eq (g : K) (m / n)
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne (m / n))] at hz
    exact g.ne_zero hz.symm
  have hy : Units.mk0 z hz0 ^ (m / n) = g := Units.ext (by simp [hz])
  refine ⟨Units.mk0 z hz0, hy, ?_⟩
  rw [← Nat.div_mul_cancel hnm, pow_mul, hy, hg]

/-- The transition map `R_{E'/F}[m](K) → R_{E/F}[n](K)` is surjective: put an `(m/n)`-th root
of `g(a)` at one chosen point of each fibre and `1` elsewhere. -/
theorem transitionR_surjective [IsSepClosed K] [CharZero K] (h : i ≤ j) :
    Function.Surjective (transitionR h) := by
  classical
  intro g
  let s := Function.surjInv (quotMap_surjective h)
  have hs : ∀ a, quotMap h (s a) = a := Function.surjInv_eq (quotMap_surjective h)
  have hroot : ∀ a : i.Quot, ∃ y : Kˣ,
      y ^ ((j.order : ℕ) / (i.order : ℕ)) = g.val a ∧ y ^ (j.order : ℕ) = 1 := fun a =>
    exists_pow_div_eq (g.val a) i.order.pos j.order.pos h.2 (g.property a)
  choose y hy using hroot
  let f : LevelMaps j := fun b => if b = s (quotMap h b) then y (quotMap h b) else 1
  have hf : f ∈ levelR j := fun b => by
    by_cases hb : b = s (quotMap h b)
    · change (if b = s (quotMap h b) then y (quotMap h b) else 1) ^ (j.order : ℕ) = 1
      rw [ite_eq_left hb]
      exact (hy _).2
    · change (if b = s (quotMap h b) then y (quotMap h b) else 1) ^ (j.order : ℕ) = 1
      rw [ite_eq_right hb, one_pow]
  refine ⟨⟨f, hf⟩, Subtype.ext (funext fun a => ?_)⟩
  change ∏ b ∈ fibre h a, f b ^ ((j.order : ℕ) / (i.order : ℕ)) = g.val a
  rw [Finset.prod_eq_single (s a)]
  · change (if s a = s (quotMap h (s a)) then y (quotMap h (s a)) else 1) ^ _ = _
    rw [hs a, ite_eq_left rfl]
    exact (hy a).1
  · intro b hb hne
    rw [mem_fibre] at hb
    change (if b = s (quotMap h b) then y (quotMap h b) else 1) ^ _ = 1
    rw [hb, ite_eq_right hne, one_pow]
  · intro hna
    exact absurd ((mem_fibre h a (s a)).mpr (hs a)) hna

/-- Kaletha (3.2): the transition map `u_{E'/F,m}(K) → u_{E/F,n}(K)` is surjective. -/
theorem transitionU_surjective [IsSepClosed K] [CharZero K] (h : i ≤ j) :
    Function.Surjective (transitionU h) := by
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨f, rfl⟩ := transitionR_surjective h g
  exact ⟨QuotientGroup.mk f, rfl⟩

/-- `R_{E/F}[n](K) = Maps(Γ_{E/F}, μ_n(K))` is finite. -/
instance (i : Level F K) : Finite (levelR i) :=
  Finite.of_injective
    (fun f : levelR i => fun x : i.Quot =>
      (⟨f.val x, (mem_rootsOfUnity _ _).mpr (f.property x)⟩ : rootsOfUnity (i.order : ℕ) K))
    (fun _ _ hfg => Subtype.ext (funext fun x => congrArg Subtype.val (congrFun hfg x)))

/-- `u_{E/F,n}(K)` is finite. -/
instance (i : Level F K) : Finite (LevelU i) :=
  Finite.of_surjective _ (QuotientGroup.mk_surjective (s := (levelDiagonal i).subgroupOf (levelR i)))

end Transition

section System

variable [IsGalois F K]

variable (F K) in
/-- The inverse system `(E/F, n) ↦ u_{E/F,n}(K)` with the transition maps (3.2), as a functor
on the opposite of the directed set of levels. -/
def levelUFunctor : (Level F K)ᵒᵖ ⥤ Type u where
  obj i := LevelU i.unop
  map f := TypeCat.ofHom (transitionU (leOfHom f.unop))
  map_id i := by
    ext x
    exact transitionU_refl _ x
  map_comp f g := by
    ext x
    exact (transitionU_transitionU _ _ _ x).symm

instance (i : (Level F K)ᵒᵖ) : Finite ((levelUFunctor F K).obj i) :=
  inferInstanceAs (Finite (LevelU i.unop))

instance (i : (Level F K)ᵒᵖ) : Nonempty ((levelUFunctor F K).obj i) :=
  inferInstanceAs (Nonempty (LevelU i.unop))

/-- A section of the inverse system `levelUFunctor` is an element of `u(K)`. -/
def sectionToU (s : (levelUFunctor F K).sections) : U F K :=
  ⟨fun j => s.val (Opposite.op j), fun _ _ h => s.property (homOfLE h).op⟩

/-- Kaletha §3.1: over a separably closed field `K` of characteristic `0`, every element of
`u_{E/F,n}(K)` lifts to `u(K)`. -/
theorem levelProj_surjective [IsSepClosed K] [CharZero K] (i : Level F K) :
    Function.Surjective (levelProj i) := by
  intro x
  obtain ⟨s, hs⟩ := (levelUFunctor F K).eval_section_surjective_of_surjective
    (fun _ _ f => transitionU_surjective (leOfHom f.unop)) (Opposite.op i) x
  exact ⟨sectionToU s, hs⟩

end System

/-- Kaletha 2016, §3.1: for every level `(E/F, n)` the projection `u(K) → u_{E/F,n}(K)` is
surjective. -/
theorem levelProjSurjective : LevelProjSurjectiveStatement.{u} := by
  intro F K _ _ _ _ _ i
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  exact levelProj_surjective i

end Langlands.Endoscopy.Rigid
