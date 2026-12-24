import Langlands.Endoscopy.Weighted.DiagonalOtherChart
import Langlands.Endoscopy.Weighted.DiagonalUniformizer

/-! # The common function field of the two quotient charts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil
open Filter

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} [NeZero n] (P : DiagonalPencil k K n) {s r : Bool} (h : s ≠ r)

theorem eventually_glues_fixed (x : P.deckFixed s) :
    ∀ᶠ m : ℕ in atTop, ∃ y : P.deckFixed r, P.Glues h m x.val y.val := by
  filter_upwards [P.eventually_glues h x.val 0] with m hm
  obtain ⟨y, hg, _⟩ := hm
  refine ⟨⟨y, ?_⟩, hg⟩
  intro ξ
  apply P.restrictPatch_injective r
  have hd := hg.deck ξ
  rw [x.property ξ] at hd
  exact hd.trans (Eq.symm hg)

variable (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra (P.deckFixed r) F] [Algebra (P.rationalPatch r) E]
    [IsScalarTower (P.deckFixed r) F E]

omit [NeZero n] in
theorem map_baseChart (x : P.deckFixed r) :
    algebraMap F E (algebraMap (P.deckFixed r) F x) =
      algebraMap (P.rationalPatch r) E x.val :=
  (IsScalarTower.algebraMap_apply (P.deckFixed r) F E x).symm

variable [IsFractionRing (P.rationalPatch r) E]

theorem otherChart_fixed_mem (x : P.deckFixed s) :
    P.otherChart h E x.val ∈ (algebraMap F E).range := by
  obtain ⟨m, y, hg⟩ := (P.eventually_glues_fixed h x).exists
  refine ⟨algebraMap (P.deckFixed r) F y /
    algebraMap (P.deckFixed r) F (P.fixedParameter r) ^ m, ?_⟩
  rw [map_div₀, map_pow, P.map_baseChart, P.map_baseChart,
    (P.glues_iff_otherChart h E _ _ _).mp hg]
  exact mul_div_cancel_right₀ _ (pow_ne_zero m (P.parameter_image_ne_zero E))

/-- Regard a regular function on the opposite quotient chart as a rational
function on the given quotient chart. -/
def otherBase : P.deckFixed s →+* F :=
  let e := RingEquiv.ofLeftInverse (Classical.choose_spec (algebraMap F E).injective.hasLeftInverse)
  e.symm.toRingHom.comp (((P.otherChart h E).comp (P.deckFixed s).val.toRingHom).codRestrict
    (algebraMap F E).range (P.otherChart_fixed_mem h F E))

theorem map_otherBase (x : P.deckFixed s) :
    algebraMap F E (P.otherBase h F E x) = P.otherChart h E x.val := by
  let e := RingEquiv.ofLeftInverse (Classical.choose_spec (algebraMap F E).injective.hasLeftInverse)
  exact congrArg Subtype.val (e.apply_symm_apply ⟨_, P.otherChart_fixed_mem h F E x⟩)

theorem otherBase_injective : Function.Injective (P.otherBase h F E) := by
  intro x y hxy
  apply Subtype.ext
  apply P.otherChart_injective h E
  rw [← P.map_otherBase h F E x, ← P.map_otherBase h F E y, hxy]

theorem otherBase_tower :
    letI := (P.otherChart h E).toAlgebra
    letI := (P.otherBase h F E).toAlgebra
    IsScalarTower (P.deckFixed s) F E :=
  letI := (P.otherChart h E).toAlgebra
  letI := (P.otherBase h F E).toAlgebra
  IsScalarTower.of_algebraMap_eq fun x => (P.map_otherBase h F E x).symm

theorem otherBase_parameter :
    algebraMap (P.deckFixed r) F (P.fixedParameter r) * P.otherBase h F E (P.fixedParameter s) =
      1 := by
  apply (algebraMap F E).injective
  rw [map_mul, map_one, P.map_baseChart, P.map_otherBase]
  exact P.otherChart_parameter h E

theorem otherBase_constant (c : k) :
    P.otherBase h F E (algebraMap k (P.deckFixed s) c) =
      algebraMap (P.deckFixed r) F (algebraMap k (P.deckFixed r) c) := by
  apply (algebraMap F E).injective
  rw [P.map_otherBase, P.map_baseChart]
  exact P.otherChart_constant h E c

theorem otherBase_eq_of_glues {m : ℕ} {x : P.deckFixed s} {y : P.deckFixed r}
    (hg : P.Glues h m x.val y.val) :
    P.otherBase h F E x = algebraMap (P.deckFixed r) F y *
      P.otherBase h F E (P.fixedParameter s) ^ m := by
  apply (algebraMap F E).injective
  rw [map_mul, map_pow, P.map_baseChart, P.map_otherBase, P.map_otherBase]
  exact P.otherChart_eq_of_glues h E hg

theorem otherBase_fraction [IsFractionRing (P.deckFixed r) F] :
    letI := (P.otherBase h F E).toAlgebra
    IsFractionRing (P.deckFixed s) F := by
  let := (P.otherBase h F E).toAlgebra
  have : FaithfulSMul (P.deckFixed s) F :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (P.otherBase_injective h F E)
  apply IsFractionRing.of_field
  intro z
  obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective (A := P.deckFixed r) z
  obtain ⟨m, ⟨a, ha⟩, b, hb⟩ :=
    ((P.eventually_glues_fixed h.symm x).and (P.eventually_glues_fixed h.symm y)).exists
  refine ⟨a, b, ?_⟩
  change _ = P.otherBase h F E a / P.otherBase h F E b
  have h0 := right_ne_zero_of_mul_eq_one (P.otherBase_parameter h F E)
  rw [P.otherBase_eq_of_glues h F E (x := a) (y := x) ha.symm,
    P.otherBase_eq_of_glues h F E (x := b) (y := y) hb.symm,
    mul_div_mul_right _ _ (pow_ne_zero _ h0)]

end Langlands.Endoscopy.Weighted.DiagonalPencil
