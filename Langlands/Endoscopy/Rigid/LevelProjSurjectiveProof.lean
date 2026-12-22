import Langlands.Endoscopy.Rigid.InnerTwistStatement
import Mathlib.CategoryTheory.CofilteredSystem

/-! # Surjectivity of the projections `u → u_{E/F,n}` (Kaletha 2016, §3.1)

Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §3.1, notes
that the transition maps of the inverse system `u_{E/F,n}` are surjective, so that every
projection `u → u_{E/F,n}` is an epimorphism. On `K`-points this is a statement about an
inverse limit of finite sets: the levels form a directed set, each `u_{E/F,n}(K)` is finite,
and the transition maps are surjective (`K` is algebraically closed, so `(m/n)`-th roots of
`n`-th roots of unity exist), hence every element of a finite level lifts to a compatible
family (`CategoryTheory.Functor.eval_section_surjective_of_surjective`).
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

namespace Level

/-- The levels form a preorder: `(E/F, n) ≤ (E'/F, m)` when `E ⊆ E'` and `n ∣ m`. -/
instance instPreorder : Preorder (Level F K) where
  toLE := inferInstance
  le_refl _ := ⟨le_rfl, dvd_rfl⟩
  le_trans _ _ _ hij hjk := ⟨hjk.1.trans hij.1, hij.2.trans hjk.2⟩

/-- Two levels have the common refinement `(EE'/F, lcm(n, n'))`. -/
instance instIsDirectedOrder : IsDirectedOrder (Level F K) where
  directed i j := ⟨⟨i.subgroup ⊓ j.subgroup, PNat.lcm i.order j.order⟩,
    ⟨fun _ hx => hx.1, PNat.dvd_iff.mp (PNat.dvd_lcm_left i.order j.order)⟩,
    ⟨fun _ hx => hx.2, PNat.dvd_iff.mp (PNat.dvd_lcm_right i.order j.order)⟩⟩

end Level

section Transition

variable [IsGalois F K] {i j k : Level F K}

omit [IsGalois F K] in
theorem quotMap_quotMap (h₁ : i ≤ j) (h₂ : j ≤ k) (c : k.Quot) :
    quotMap h₁ (quotMap h₂ c) = quotMap (le_trans h₁ h₂) c := by
  induction c using QuotientGroup.induction_on with
  | H τ => rfl

omit [IsGalois F K] in
theorem quotMap_refl (h : i ≤ i) (a : i.Quot) : quotMap h a = a := by
  induction a using QuotientGroup.induction_on with
  | H τ => rfl

omit [IsGalois F K] in
theorem quotMap_surjective (h : i ≤ j) : Function.Surjective (quotMap h) := by
  intro a
  induction a using QuotientGroup.induction_on with
  | H τ => exact ⟨QuotientGroup.mk τ, rfl⟩

theorem fibre_refl (h : i ≤ i) (a : i.Quot) : fibre h a = {a} := by
  ext b
  rw [mem_fibre, quotMap_refl, Finset.mem_singleton]

theorem transitionMaps_refl (h : i ≤ i) (f : LevelMaps i) : transitionMaps h f = f := by
  funext a
  rw [transitionMaps_apply, fibre_refl, Finset.prod_singleton, Nat.div_self i.order.pos,
    pow_one]

theorem transitionMaps_trans (h₁ : i ≤ j) (h₂ : j ≤ k) (f : LevelMaps k) :
    transitionMaps h₁ (transitionMaps h₂ f) = transitionMaps (le_trans h₁ h₂) f := by
  classical
  funext a
  have hexp : (k.order : ℕ) / (i.order : ℕ) =
      (k.order : ℕ) / (j.order : ℕ) * ((j.order : ℕ) / (i.order : ℕ)) := by
    refine Nat.div_eq_of_eq_mul_left i.order.pos ?_
    rw [mul_assoc, Nat.div_mul_cancel h₁.2, Nat.div_mul_cancel h₂.2]
  rw [transitionMaps_apply, transitionMaps_apply, hexp,
    ← Finset.prod_fiberwise_of_maps_to (t := fibre h₁ a) (g := quotMap h₂) fun c hc => by
      rw [mem_fibre, quotMap_quotMap, (mem_fibre _ _ _).mp hc]]
  refine Finset.prod_congr rfl fun b hb => ?_
  rw [transitionMaps_apply, ← Finset.prod_pow]
  refine Finset.prod_congr ?_ fun c _ => (pow_mul _ _ _).symm
  ext c
  rw [Finset.mem_filter, mem_fibre, mem_fibre]
  constructor
  · intro hc
    refine ⟨?_, hc⟩
    rw [← quotMap_quotMap h₁ h₂, hc, (mem_fibre _ _ _).mp hb]
  · exact fun hc => hc.2

theorem transitionU_refl (h : i ≤ i) (x : LevelU i) : transitionU h x = x := by
  induction x using QuotientGroup.induction_on with
  | H f => exact congrArg QuotientGroup.mk (Subtype.ext (transitionMaps_refl h f.val))

theorem transitionU_trans (h₁ : i ≤ j) (h₂ : j ≤ k) (x : LevelU k) :
    transitionU h₁ (transitionU h₂ x) = transitionU (le_trans h₁ h₂) x := by
  induction x using QuotientGroup.induction_on with
  | H f => exact congrArg QuotientGroup.mk (Subtype.ext (transitionMaps_trans h₁ h₂ f.val))

/-- Over an algebraically closed `K` the transition map `R_{E'/F}[m](K) → R_{E/F}[n](K)` is
surjective: over each `a ∈ Γ_{E/F}` put an `(m/n)`-th root of `g(a)` at one chosen point of the
fibre and `1` elsewhere. -/
theorem transitionR_surjective [IsAlgClosed K] (h : i ≤ j) :
    Function.Surjective (transitionR h) := by
  classical
  intro g
  obtain ⟨e, he⟩ : ∃ e, e = (j.order : ℕ) / (i.order : ℕ) := ⟨_, rfl⟩
  have hepos : 0 < e := he ▸ Nat.div_pos (Nat.le_of_dvd j.order.pos h.2) i.order.pos
  have hje : (j.order : ℕ) = e * i.order := by rw [he, Nat.div_mul_cancel h.2]
  have hroot : ∀ a : i.Quot, ∃ r : Kˣ, r ^ e = g.val a := fun a => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((g.val a : Kˣ) : K) hepos
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hepos.ne'] at hz
      exact (g.val a).ne_zero hz.symm
    exact ⟨Units.mk0 z hz0, Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, hz])⟩
  choose r hr using hroot
  obtain ⟨s, hs⟩ : ∃ s : i.Quot → j.Quot, ∀ a, quotMap h (s a) = a :=
    ⟨Function.surjInv (quotMap_surjective h), Function.surjInv_eq (quotMap_surjective h)⟩
  let f : LevelMaps j := fun b => if s (quotMap h b) = b then r (quotMap h b) else 1
  have hf : f ∈ levelR j := by
    intro b
    change (if s (quotMap h b) = b then r (quotMap h b) else 1) ^ (j.order : ℕ) = 1
    split_ifs
    · rw [hje, pow_mul, hr, g.property]
    · exact one_pow _
  refine ⟨⟨f, hf⟩, Subtype.ext (funext fun a => ?_)⟩
  change ∏ b ∈ fibre h a, f b ^ ((j.order : ℕ) / (i.order : ℕ)) = g.val a
  rw [← he, Finset.prod_eq_single_of_mem (s a) ((mem_fibre h a (s a)).mpr (hs a))]
  · change (if s (quotMap h (s a)) = s a then r (quotMap h (s a)) else 1) ^ e = g.val a
    simp [hs a, hr]
  · intro b hb hne
    change (if s (quotMap h b) = b then r (quotMap h b) else 1) ^ e = 1
    simp [(mem_fibre h a b).mp hb, Ne.symm hne]

/-- Over an algebraically closed `K` the transition map `u_{E'/F,m}(K) → u_{E/F,n}(K)` is
surjective. -/
theorem transitionU_surjective [IsAlgClosed K] (h : i ≤ j) :
    Function.Surjective (transitionU h) := by
  intro x
  induction x using QuotientGroup.induction_on with
  | H g =>
    obtain ⟨f, rfl⟩ := transitionR_surjective h g
    exact ⟨QuotientGroup.mk f, rfl⟩

/-- `R_{E/F}[n](K)` is finite: its elements are maps from the finite group `Γ_{E/F}` to the
finite group `μ_n(K)`. -/
instance levelR_finite (i : Level F K) : Finite (levelR i) := by
  refine Finite.of_injective (fun f : levelR i => fun a =>
    (⟨f.val a, (mem_rootsOfUnity _ _).mpr (f.property a)⟩ : rootsOfUnity (i.order : ℕ) K)) ?_
  intro f g hfg
  exact Subtype.ext (funext fun a => congrArg Subtype.val (congrFun hfg a))

/-- `u_{E/F,n}(K)` is finite. -/
instance levelU_finite (i : Level F K) : Finite (LevelU i) :=
  inferInstance

variable (F K) in
/-- The inverse system `(E/F, n) ↦ u_{E/F,n}(K)` of Kaletha §3.1, as a functor on the opposite
of the directed set of levels. -/
def levelSystem : (Level F K)ᵒᵖ ⥤ Type u where
  obj i := LevelU i.unop
  map f := TypeCat.ofHom (transitionU (leOfHom f.unop))
  map_id _ := by
    ext x
    exact transitionU_refl _ x
  map_comp _ _ := by
    ext x
    exact (transitionU_trans _ _ x).symm

/-- Over an algebraically closed `K` every projection `u(K) → u_{E/F,n}(K)` is surjective. -/
theorem levelProj_surjective [IsAlgClosed K] (i : Level F K) :
    Function.Surjective (levelProj (F := F) (K := K) i) := by
  intro x
  have : ∀ j : (Level F K)ᵒᵖ, Nonempty ((levelSystem F K).obj j) :=
    fun j => ⟨(1 : LevelU j.unop)⟩
  have : ∀ j : (Level F K)ᵒᵖ, Finite ((levelSystem F K).obj j) :=
    fun j => levelU_finite j.unop
  obtain ⟨s, hs⟩ := Functor.eval_section_surjective_of_surjective (levelSystem F K)
    (fun _ _ f => transitionU_surjective (leOfHom f.unop)) (Opposite.op i) x
  exact ⟨⟨fun j => s.val (Opposite.op j), fun _ _ h => s.property (homOfLE h).op⟩, hs⟩

end Transition

/-- Kaletha §3.1: for every level `(E/F, n)` the projection `u → u_{E/F,n}` is surjective on
`K`-points. A separable closure of a field of characteristic zero is algebraically closed. -/
theorem levelProjSurjective : LevelProjSurjectiveStatement := by
  intro F K _ _ _ _ _ i
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  exact levelProj_surjective i

end Langlands.Endoscopy.Rigid
