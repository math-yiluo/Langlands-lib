import Langlands.Representation.RealReductive.DualTorusDifferenceLattice
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Counting the sign patterns on anti-invariant coroots -/

set_option autoImplicit false

noncomputable section

open Multiplicative
open scoped BigOperators Matrix

namespace Langlands.RealReductive

variable {ι J : Type*} [Fintype ι]

private def dualTorusEvaluationAt (a : ι → ℤ) : (ι → ℂˣ) →* ℂˣ where
  toFun t := dualTorusEvaluation t (ofAdd a)
  map_one' := by
    change (∏ i, (1 : ℂˣ) ^ a i) = 1
    simp
  map_mul' t s := by
    change (∏ i, (t i * s i) ^ a i) = (∏ i, t i ^ a i) * (∏ i, s i ^ a i)
    simp only [mul_zpow, Finset.prod_mul_distrib]

/-- Fixed points for the action on the dual torus given by pullback along `S`. -/
def fixedDualTorus (S : Matrix ι ι ℤ) : Subgroup (ι → ℂˣ) :=
  (MonoidHom.pi fun j => dualTorusEvaluationAt (fun i => S i j)).eqLocus (MonoidHom.id _)

theorem mem_fixedDualTorus_iff (S : Matrix ι ι ℤ) (t : ι → ℂˣ) :
    t ∈ fixedDualTorus S ↔ ∀ j, (∏ i, t i ^ S i j) = t j :=
  ⟨fun h j => congrFun h j, fun h => funext h⟩

/-- The submodule spanned by the images of the coroots in the difference lattice quotient. -/
def torusCorootClassSpan (S : Matrix ι ι ℤ) (a : J → ι → ℤ) :
    Submodule ℤ ((ι → ℤ) ⧸ torusDifferenceLattice S) :=
  Submodule.span ℤ (Set.range fun j => (torusDifferenceLattice S).mkQ (a j))

private abbrev corootClass (S : Matrix ι ι ℤ) (a : J → ι → ℤ) (j : J) :
    torusCorootClassSpan S a :=
  ⟨(torusDifferenceLattice S).mkQ (a j), Submodule.subset_span (Set.mem_range_self j)⟩

theorem torusCorootClassSpan_finite [Fintype J] (S : Matrix ι ι ℤ) (a : J → ι → ℤ)
    (ha : ∀ j, S *ᵥ a j = -a j) :
    Finite (torusCorootClassSpan S a) := by
  classical
  let D := torusDifferenceLattice S
  have htwo (j : J) : (2 : ℤ) • D.mkQ (a j) = 0 := by
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      mem_torusDifferenceLattice_iff]
    exact ⟨a j, by rw [ha j, sub_neg_eq_add, two_smul]⟩
  let coeff (b : Bool) : ℤ := if b then 1 else 0
  let f (b : J → Bool) : torusCorootClassSpan S a := ∑ j, coeff (b j) • corootClass S a j
  apply Finite.of_surjective f
  intro x
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp x.property
  refine ⟨fun j => decide (c j % 2 = 1), Subtype.ext ?_⟩
  change (torusCorootClassSpan S a).subtype (f _) = x.val
  simp only [f, map_sum, map_smul]
  change (∑ j, coeff (decide (c j % 2 = 1)) • D.mkQ (a j)) = x.val
  rw [← hc]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hb : coeff (decide (c j % 2 = 1)) = c j % 2 := by
    rcases Int.emod_two_eq_zero_or_one (c j) with h | h <;> simp [coeff, h]
  calc
    coeff (decide (c j % 2 = 1)) • D.mkQ (a j) = (c j % 2) • D.mkQ (a j) := by rw [hb]
    _ = (c j % 2 + c j / 2 * 2) • D.mkQ (a j) := by
      rw [add_smul, mul_smul, htwo, smul_zero, add_zero]
    _ = c j • D.mkQ (a j) := by rw [mul_comm (c j / 2), Int.emod_add_mul_ediv]

private def fixedDualTorusQuotientCharacter (S : Matrix ι ι ℤ) (t : fixedDualTorus S) :
    Multiplicative ((ι → ℤ) ⧸ torusDifferenceLattice S) →* ℂˣ :=
  let l := (dualTorusEvaluation t.val).toAdditiveRight.toIntLinearMap
  ((torusDifferenceLattice S).liftQ l (by
    intro x hx
    apply LinearMap.mem_ker.mpr
    change dualTorusEvaluation t.val (ofAdd x) = 1
    by_contra h
    exact (exists_fixed_dual_point_iff_not_mem_torusDifferenceLattice S x).mp
      ⟨t.val, (mem_fixedDualTorus_iff S t.val).mp t.property, h⟩ hx)).toAddMonoidHom.toMultiplicativeLeft

private theorem fixedDualTorusQuotientCharacter_mkQ (S : Matrix ι ι ℤ) (t : fixedDualTorus S)
    (x : ι → ℤ) :
    fixedDualTorusQuotientCharacter S t (ofAdd ((torusDifferenceLattice S).mkQ x)) =
      dualTorusEvaluation t.val (ofAdd x) :=
  rfl

private def fixedDualTorusCorootCharacters (S : Matrix ι ι ℤ) (a : J → ι → ℤ) :
    fixedDualTorus S →* (Multiplicative (torusCorootClassSpan S a) →* ℂˣ) where
  toFun t := (fixedDualTorusQuotientCharacter S t).comp
    (torusCorootClassSpan S a).subtype.toAddMonoidHom.toMultiplicative
  map_one' := by
    apply MonoidHom.ext
    intro b
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective (torusDifferenceLattice S) b.toAdd.val
    change fixedDualTorusQuotientCharacter S 1 (ofAdd b.toAdd.val) = 1
    rw [← hx, fixedDualTorusQuotientCharacter_mkQ]
    exact (dualTorusEvaluationAt x).map_one
  map_mul' t s := by
    apply MonoidHom.ext
    intro b
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective (torusDifferenceLattice S) b.toAdd.val
    change fixedDualTorusQuotientCharacter S (t * s) (ofAdd b.toAdd.val) =
      fixedDualTorusQuotientCharacter S t (ofAdd b.toAdd.val) *
        fixedDualTorusQuotientCharacter S s (ofAdd b.toAdd.val)
    rw [← hx, fixedDualTorusQuotientCharacter_mkQ, fixedDualTorusQuotientCharacter_mkQ,
      fixedDualTorusQuotientCharacter_mkQ]
    exact (dualTorusEvaluationAt x).map_mul t.val s.val

private def evaluateCorootCharacters (S : Matrix ι ι ℤ) (a : J → ι → ℤ) :
    (Multiplicative (torusCorootClassSpan S a) →* ℂˣ) →* (J → ℂˣ) :=
  MonoidHom.pi fun j => MonoidHom.eval (ofAdd (corootClass S a j))

private theorem evaluateCorootCharacters_injective [Fintype J]
    (S : Matrix ι ι ℤ) (a : J → ι → ℤ) :
    Function.Injective (evaluateCorootCharacters S a) := by
  classical
  apply (injective_iff_map_eq_one _).mpr
  intro χ hχ
  apply MonoidHom.ext
  intro b
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp b.toAdd.property
  have hb : b = ∏ j, (ofAdd (corootClass S a j)) ^ c j := by
    simp only [← ofAdd_zsmul, ← ofAdd_sum]
    apply congrArg ofAdd
    apply Subtype.ext
    change b.toAdd.val = (torusCorootClassSpan S a).subtype _
    simp only [map_sum, map_smul]
    exact hc.symm
  change χ b = 1
  rw [hb, map_prod]
  refine Finset.prod_eq_one fun j _ => ?_
  have hj : χ (ofAdd (corootClass S a j)) = 1 := congrFun hχ j
  rw [map_zpow, hj, one_zpow]

/-- The simultaneous evaluations of fixed dual points on the given coroots. -/
def fixedDualTorusCorootEvaluation (S : Matrix ι ι ℤ) (a : J → ι → ℤ) :
    fixedDualTorus S →* (J → ℂˣ) :=
  (evaluateCorootCharacters S a).comp (fixedDualTorusCorootCharacters S a)

theorem fixedDualTorusCorootEvaluation_apply (S : Matrix ι ι ℤ) (a : J → ι → ℤ)
    (t : fixedDualTorus S) (j : J) :
    fixedDualTorusCorootEvaluation S a t j = dualTorusEvaluation t.val (ofAdd (a j)) :=
  rfl

private theorem fixedDualTorusCorootCharacters_surjective (S : Matrix ι ι ℤ) (a : J → ι → ℤ)
    [Finite (torusCorootClassSpan S a)] :
    Function.Surjective (fixedDualTorusCorootCharacters S a) := by
  let M := Multiplicative (torusCorootClassSpan S a)
  have : NeZero (Monoid.exponent M) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent M) :=
    ⟨⟨_, Complex.isPrimitiveRoot_exp _ NeZero.out⟩, rootsOfUnity.isCyclic _ _⟩
  let f := fixedDualTorusCorootCharacters S a
  let e := CommGroup.subgroupOrderIsoSubgroupMonoidHom M ℂ
  have hann : e.symm (OrderDual.toDual f.range) = ⊥ := by
    refine le_antisymm (fun b hb => ?_) bot_le
    by_contra hb'
    have hbne : b ≠ 1 := fun h => hb' (h ▸ Subgroup.one_mem _)
    let D := torusDifferenceLattice S
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective D b.toAdd.val
    have hxne : x ∉ D := by
      intro hm
      apply hbne
      exact congrArg ofAdd (Subtype.ext (hx.symm.trans ((Submodule.Quotient.mk_eq_zero D).mpr hm)))
    obtain ⟨t, ht, htx⟩ := (exists_fixed_dual_point_iff_not_mem_torusDifferenceLattice S x).mpr hxne
    let d : fixedDualTorus S := ⟨t, (mem_fixedDualTorus_iff S t).mpr ht⟩
    have heval := (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_symm_iff ℂ f.range b).mp
      hb (f d) ⟨d, rfl⟩
    apply htx
    change fixedDualTorusQuotientCharacter S d (ofAdd b.toAdd.val) = 1 at heval
    rwa [← hx, fixedDualTorusQuotientCharacter_mkQ] at heval
  have hr := congrArg e hann
  rw [e.apply_symm_apply, e.map_bot] at hr
  exact MonoidHom.range_eq_top.mp hr

/-- The order of the class span equals the number of simultaneous fixed-dual-point evaluations. -/
theorem card_fixedDualTorusCorootEvaluation_range [Fintype J]
    (S : Matrix ι ι ℤ) (a : J → ι → ℤ) (ha : ∀ j, S *ᵥ a j = -a j) :
    Nat.card (fixedDualTorusCorootEvaluation S a).range = Nat.card (torusCorootClassSpan S a) := by
  let H := torusCorootClassSpan S a
  have : Finite H := torusCorootClassSpan_finite S a ha
  let M := Multiplicative H
  have : NeZero (Monoid.exponent M) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent M) :=
    ⟨⟨_, Complex.isPrimitiveRoot_exp _ NeZero.out⟩, rootsOfUnity.isCyclic _ _⟩
  have hr : (fixedDualTorusCorootEvaluation S a).range = (evaluateCorootCharacters S a).range := by
    rw [fixedDualTorusCorootEvaluation, MonoidHom.range_comp,
      MonoidHom.range_eq_top.mpr (fixedDualTorusCorootCharacters_surjective S a),
      Subgroup.map_top]
  rw [hr, ← Nat.card_congr (MonoidHom.ofInjective (evaluateCorootCharacters_injective S a)).toEquiv,
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity M ℂ]
  rfl

end Langlands.RealReductive
