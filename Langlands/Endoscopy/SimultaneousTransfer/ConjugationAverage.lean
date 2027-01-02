import Langlands.Endoscopy.SimultaneousTransfer.TestConjugation
import Langlands.Endoscopy.SimultaneousTransfer.OrbitProperCriterion
import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleOrbitProperReduction
import Langlands.Endoscopy.SimultaneousTransfer.TransitionCharacter
import Langlands.Representation.Compact.NormalizedAverage

/-! # Compact averaging of source tests at fixed orbital class -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme HarmonicAnalysis
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (X : SourceSpace F)

namespace SourceSpace

/-- The character corrects the pullback so that the source class is fixed. -/
def conjAction : _root_.Representation ℂ (rationalPoints X.G) (SchwartzBruhat (rationalPoints X.G)) where
  toFun g := {
    toFun f := (X.D.ω g : ℂ) • X.pullConj g f
    map_add' f h := by
      apply Subtype.ext
      funext x
      exact mul_add (X.D.ω g : ℂ) (f (X.conjugation g x)) (h (X.conjugation g x))
    map_smul' a f := by
      apply Subtype.ext
      funext x
      exact mul_left_comm (X.D.ω g : ℂ) a (f (X.conjugation g x)) }
  map_one' := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    change (X.D.ω 1 : ℂ) * f ((rationalTwist X.α).conj 1 x) = f x
    rw [map_one, Units.val_one, one_mul, twistedSpace_conj_one]
  map_mul' g k := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    change (X.D.ω (g * k) : ℂ) * f ((rationalTwist X.α).conj (g * k) x) =
      (X.D.ω g : ℂ) * ((X.D.ω k : ℂ) * f ((rationalTwist X.α).conj k ((rationalTwist X.α).conj g x)))
    rw [map_mul, Units.val_mul, mul_assoc, TwistedSpace.conj_mul]

theorem conjAction_apply (g : rationalPoints X.G) (f : SchwartzBruhat (rationalPoints X.G))
    (x : rationalPoints X.G) : X.conjAction g f x = (X.D.ω g : ℂ) * f (X.conjugation g x) := rfl

theorem classOf_conjAction (g : rationalPoints X.G) (f : SchwartzBruhat (rationalPoints X.G)) :
    X.tests.classOf (X.conjAction g f) = X.tests.classOf f := by
  change X.tests.classOf ((X.D.ω g : ℂ) • X.pullConj g f) = _
  rw [map_smul, X.classOf_pullConj, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]

theorem smooth_conjAction : IsSmooth X.conjAction := by
  let := Plancherel.rationalPoints_nonarchimedeanGroup X.G
  intro f
  have hc : IsCompact (Function.support f) := by
    rw [← SchwartzBruhat.tsupport_eq_support]
    exact f.hasCompactSupport
  have ha : ∀ᶠ g in 𝓝 (1 : rationalPoints X.G), ∀ x ∈ Function.support f,
      f ((rationalTwist X.α).conj g x) = f x := by
    apply hc.eventually_forall_of_forall_eventually
    intro x _
    have h := f.locallyConstant.comp_continuous
      (TwistedSpace.continuous_conj (rationalTwist X.α) (rationalTwist_isTopological X.α))
    filter_upwards [h.eventually_eq (1, x), (f.locallyConstant.comp_continuous
      (continuous_snd (X := rationalPoints X.G))).eventually_eq (1, x)] with p hp hp'
    change f ((rationalTwist X.α).conj p.1 p.2) = f ((rationalTwist X.α).conj 1 x) at hp
    rw [twistedSpace_conj_one] at hp
    exact hp.trans hp'.symm
  have hw := (RankinSelberg.isLocallyConstant_of_continuous_complex_character X.D.ω
    (Units.isEmbedding_val₀.continuous_iff.mpr X.D.continuous)).eventually_eq 1
  obtain ⟨K, hk⟩ := NonarchimedeanGroup.is_nonarchimedean _ (ha.and hw)
  refine ⟨K, ?_⟩
  intro g
  change X.conjAction g.val f = f
  apply Subtype.ext
  funext x
  have hg := hk g.property
  rw [conjAction_apply, hg.2, map_one, Units.val_one, one_mul]
  by_cases hx : x ∈ Function.support f
  · exact hg.1 x hx
  by_cases hy : X.conjugation g.val x ∈ Function.support f
  · have hi := (hk (K.inv_mem g.property)).1 _ hy
    exact (hi.symm.trans (congrArg (fun t => f t) (TwistedSpace.conj_inv_conj _ _ _)))
  · exact (not_ne_iff.mp hy).trans (not_ne_iff.mp hx).symm

variable (K : Subgroup (rationalPoints X.G)) (hc : IsCompact (K : Set (rationalPoints X.G)))

/-- Projection onto the compact subgroup's fixed tests for the corrected action. -/
def conjAverage : SchwartzBruhat (rationalPoints X.G) →ₗ[ℂ] SchwartzBruhat (rationalPoints X.G) :=
  Compact.normalizedAverage X.conjAction X.smooth_conjAction K hc Compact.InvertibleProOrder.of_charZero

theorem conjAverage_fixed {g : rationalPoints X.G} (hg : g ∈ K)
    (f : SchwartzBruhat (rationalPoints X.G)) :
    X.conjAction g (X.conjAverage K hc f) = X.conjAverage K hc f :=
  Compact.normalizedAverage_fixed _ _ _ _ _ hg f

theorem classOf_conjAverage (f : SchwartzBruhat (rationalPoints X.G)) :
    X.tests.classOf (X.conjAverage K hc f) = X.tests.classOf f :=
  Compact.map_normalizedAverage_const _ _ _ _ _ X.tests.classOf f _ (fun g _ => X.classOf_conjAction g f)

theorem conjAverage_zero (f : SchwartzBruhat (rationalPoints X.G)) (x : rationalPoints X.G)
    (h : ∀ g ∈ K, f (X.conjugation g x) = 0) : X.conjAverage K hc f x = 0 := by
  let ev : SchwartzBruhat (rationalPoints X.G) →ₗ[ℂ] ℂ :=
    (LinearMap.proj x).comp (schwartzBruhatSubmodule _).subtype
  refine Compact.map_normalizedAverage_const X.conjAction X.smooth_conjAction K hc
    Compact.InvertibleProOrder.of_charZero ev f 0 ?_
  intro g hg
  change X.conjAction g f x = 0
  rw [conjAction_apply, h g hg, mul_zero]

/-- A nontrivial stabilizer character forces the fixed test to vanish at this point. -/
theorem fixed_zero_of_stabilizer {f : SchwartzBruhat (rationalPoints X.G)}
    (hf : ∀ g ∈ K, X.conjAction g f = f) {x g : rationalPoints X.G} (hg : g ∈ K)
    (hfix : X.conjugation g x = x) (hw : X.D.ω g ≠ 1) : f x = 0 := by
  have he := X.conjAction_apply g f x
  rw [hf g hg, hfix] at he
  by_contra hn
  exact hw (Units.ext (mul_right_cancel₀ hn (he.symm.trans (one_mul _).symm)))

theorem conjAverage_zero_of_stabilizer (f : SchwartzBruhat (rationalPoints X.G))
    {x g : rationalPoints X.G} (hg : g ∈ K) (hfix : X.conjugation g x = x) (hw : X.D.ω g ≠ 1) :
    X.conjAverage K hc f x = 0 :=
  X.fixed_zero_of_stabilizer K (fun _ hk => X.conjAverage_fixed K hc hk f) hg hfix hw

end SourceSpace
end Langlands.Endoscopy.SimultaneousTransfer
