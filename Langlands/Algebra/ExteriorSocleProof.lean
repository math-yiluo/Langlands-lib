import Langlands.Algebra.ExteriorSocle
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Algebra.Tower

/-! # Testing freeness by lifting the exterior socle -/

universe u v w z

namespace Langlands.Algebra

open Module ExteriorAlgebra Set.powersetCard

namespace ExteriorSocle

variable {F V I : Type*} [Field F] [AddCommGroup V] [Module F V]
  [LinearOrder I] [Fintype I] (b : Basis I F V)
  {M : Type*} [AddCommGroup M] [Module F M] [Module (ExteriorAlgebra F V) M]
  [IsScalarTower F (ExteriorAlgebra F V) M]

omit [Module F M] [IsScalarTower F (ExteriorAlgebra F V) M] in
/-- A monomial of greatest length acting nontrivially gives a socle vector. -/
lemma detect (x : M) (hx : x ≠ 0) :
    ∃ s, b.ExteriorAlgebra s • x ≠ 0 ∧ ∀ t : Finset I, t.Nonempty →
      b.ExteriorAlgebra t • b.ExteriorAlgebra s • x = 0 := by
  classical
  let B := b.ExteriorAlgebra
  let T := Finset.univ.filter fun s => B s • x ≠ 0
  have hT : T.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hunit : B ∅ = 1 := by
      unfold B
      rw [basis_apply_ofCard b Finset.card_empty]
      exact ιMulti_zero_apply _
    rwa [hunit, one_smul]
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image T Finset.card hT
  refine ⟨s, (Finset.mem_filter.mp hs).2, ?_⟩
  intro t ht
  rw [← mul_smul]
  let t' := ofCard (s := t) rfl
  let s' := ofCard (s := s) rfl
  by_cases hd : Disjoint t'.val s'.val
  · have hu : B (disjUnion hd) • x = 0 := by
      by_contra h
      have hle := hmax (disjUnion hd) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [coe_disjUnion, Finset.card_disjUnion] at hle
      exact (Nat.lt_add_of_pos_left (Finset.card_pos.mpr ht)).not_ge hle
    have hmul : B t * B s = _ := basis_mul_of_disjoint b t' s' hd
    change (B t * B s) • x = 0
    rw [hmul, smul_assoc, hu, smul_zero]
  · have hmul : B t * B s = 0 := basis_mul_of_not_disjoint b t' s' hd
    exact (congrArg (· • x) hmul).trans (zero_smul _ _)

/-- Project the orbit under every monomial onto a subspace containing the socle. -/
lemma dimension_bound [Module.Finite F M] (J : Submodule F M)
    (hJ : ∀ x : M, (∀ s : Finset I, s.Nonempty → b.ExteriorAlgebra s • x = 0) → x ∈ J) :
    finrank F M ≤ Fintype.card (Finset I) * finrank F J := by
  obtain ⟨L, hL⟩ := J.exists_isCompl
  let p := J.projectionOnto L hL
  let D : M →ₗ[F] (Finset I → J) := LinearMap.pi fun s =>
    p.comp (Algebra.lsmul F F M (b.ExteriorAlgebra s))
  have hinj : Function.Injective D := by
    refine (injective_iff_map_eq_zero D).mpr ?_
    intro x hx
    by_contra h
    obtain ⟨s, hs, hkill⟩ := detect b x h
    have hp : p (b.ExteriorAlgebra s • x) = 0 := congrFun hx s
    rw [show p (b.ExteriorAlgebra s • x) = ⟨_, hJ _ hkill⟩ from
      Submodule.projectionOnto_apply_of_mem_left hL (hJ _ hkill)] at hp
    exact hs (congrArg Subtype.val hp)
  simpa [finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective hinj

/-- Left multiplication by a signed complementary monomial isolates the given
coordinate when all terms of smaller degree vanish. -/
lemma complement (s : Finset I) :
    ∃ a : ExteriorAlgebra F V, ∀ x : ExteriorAlgebra F V,
      (∀ t ∈ (b.ExteriorAlgebra.repr x).support, s.card ≤ t.card) →
      a * x = b.ExteriorAlgebra.repr x s • b.ExteriorAlgebra Finset.univ := by
  classical
  let B := b.ExteriorAlgebra
  let u := ofCard (s := sᶜ) rfl
  let v := ofCard (s := s) rfl
  have d : Disjoint u.val v.val := disjoint_compl_left
  have e : (disjUnion d).val = Finset.univ := by
    rw [coe_disjUnion, Finset.disjUnion_eq_union]
    change sᶜ ∪ s = Finset.univ
    ext i
    simp [or_comm, em]
  let a := (Equiv.Perm.sign (permOfDisjoint d))⁻¹ • B sᶜ
  have diag : a * B s = B Finset.univ := by
    have h : B sᶜ * B s = _ := basis_mul_of_disjoint b u v d
    rw [e] at h
    dsimp only [a]
    rw [smul_mul_assoc, h, inv_smul_smul]
  refine ⟨a, ?_⟩
  intro x hx
  change a * x = B.repr x s • B Finset.univ
  conv_lhs => rhs; rw [← B.sum_repr x]
  rw [Finset.mul_sum, Finset.sum_eq_single s, mul_smul_comm, diag]
  · intro t _ hts
    by_cases h : B.repr x t = 0
    · rw [h, zero_smul, mul_zero]
    have hn : ¬Disjoint u.val t := by
      intro hd
      have hsub : t ⊆ s := disjoint_compl_left_iff.mp hd
      exact hts (Finset.eq_of_subset_of_card_le hsub (hx t (Finsupp.mem_support_iff.mpr h)))
    have hz : B sᶜ * B t = 0 := basis_mul_of_not_disjoint b u (ofCard (s := t) rfl) hn
    dsimp only [a]
    rw [mul_smul_comm, smul_mul_assoc, hz, smul_zero, smul_zero]
  · simp

/-- If the top images are independent over the ground field, the original
family is independent over the exterior algebra. -/
lemma independent {D : Type*} [Fintype D] (y : D → M)
    (hy : LinearIndependent F (fun i => b.ExteriorAlgebra Finset.univ • y i)) :
    LinearIndependent (ExteriorAlgebra F V) y := by
  classical
  let B := b.ExteriorAlgebra
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  by_contra hi
  let S := fun j => (B.repr (c j)).support
  have hne : (Finset.univ.biUnion S).Nonempty := by
    obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr
      ((map_ne_zero_iff B.repr B.repr.injective).mpr hi)
    exact ⟨s, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hs⟩⟩
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image _ Finset.card hne
  obtain ⟨a, ha⟩ := complement b s
  let d := fun j => B.repr (c j) s
  have he (j) : a • c j • y j = d j • B Finset.univ • y j := by
    rw [← mul_smul, ha _ (fun t ht =>
      hmin t (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ht⟩)), smul_assoc]
  have hr : ∑ j, d j • B Finset.univ • y j = 0 := by
    simp_rw [← he]
    rw [← Finset.smul_sum, hc, smul_zero]
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hs
  exact (Finsupp.mem_support_iff.mp hj) (Fintype.linearIndependent_iff.mp hy d hr j)

end ExteriorSocle

/-- Lifts of a basis of the top image freely generate the module when that
image contains every vector killed by the positive monomials. -/
theorem exteriorSocle : ExteriorSocleStatement.{u, v, w, z} := by
  intro F _ V _ _ I _ _ b M _ _ _ _ _ h
  let A := ExteriorAlgebra F V
  let B := b.ExteriorAlgebra
  let : Module.Finite F A := Module.Finite.of_basis B
  let J := LinearMap.range (Algebra.lsmul F F M (B Finset.univ))
  let C := Module.finBasis F J
  obtain ⟨y, hy⟩ := Classical.axiomOfChoice (fun i => (C i).property)
  have hlin : LinearIndependent F (fun i => B Finset.univ • y i) := by
    have e : (fun i => B Finset.univ • y i) = J.subtype ∘ C := funext hy
    rw [e]
    exact C.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr J.subtype_injective)
  let L : (Fin (finrank F J) → A) →ₗ[A] M :=
    { toFun := fun c => ∑ i, c i • y i
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum, mul_smul] }
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr ?_
    intro c hc
    exact funext (Fintype.linearIndependent_iff.mp (ExteriorSocle.independent b y hlin) c hc)
  have hdim : finrank F (Fin (finrank F J) → A) = finrank F M := by
    refine le_antisymm (LinearMap.finrank_le_finrank_of_injective
      (f := L.restrictScalars F) hinj) ?_
    have ha : finrank F A = Fintype.card (Finset I) := finrank_eq_card_basis B
    simpa [finrank_pi_fintype, ha, Nat.mul_comm] using ExteriorSocle.dimension_bound b J h
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.restrictScalars F)
      hdim).mp hinj
  exact Module.Free.of_equiv (LinearEquiv.ofBijective L ⟨hinj, hsurj⟩)

end Langlands.Algebra
