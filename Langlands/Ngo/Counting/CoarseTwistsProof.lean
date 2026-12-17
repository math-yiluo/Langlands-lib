import Langlands.Ngo.Counting.CoarseTwists
import Langlands.CategoryTheory.FixedGroupoidMassProof
import Langlands.CategoryTheory.GroupoidCardinality.Basic

/-! # Fixed structures on an action groupoid and the mass of twists -/

open CategoryTheory CategoryTheory.Endofunctor Langlands.GroupoidCardinality

namespace Langlands.Ngo.Counting

universe u v t r w

/-- The label of a structure arrow recovers the twist, and every compatible
label gives a unique morphism of fixed structures. -/
theorem readTwist_isEquivalence {P : Type u} [Group P] {M : Type v} [MulAction P M]
    (σ : P ≃* P) (τ : M ≃ M) (he : ∀ h m, τ (h • m) = σ h • τ m) :
    (readTwist σ τ he).IsEquivalence := by
  have faithful : (readTwist σ τ he).Faithful := by
    constructor
    intro x y f g hfg
    apply ObjectProperty.hom_ext _
    apply Algebra.Hom.ext
    apply Functor.Elements.hom_ext
    exact congrArg (fun k => k.hom) hfg
  have full : (readTwist σ τ he).Full := by
    constructor
    intro x y f
    have hf : (f.hom : P) • ((readTwist σ τ he).obj x).back =
        ((readTwist σ τ he).obj y).back := f.map_val
    let g : x.carrier ⟶ y.carrier := ⟨f.hom, congrArg TwistedPoint.point hf⟩
    have ht : f.hom * x.obj.str.hom * (σ f.hom)⁻¹ = y.obj.str.hom :=
      congrArg TwistedPoint.twist hf
    have square : (actionFrobenius σ τ he).map g ≫ y.obj.str = x.obj.str ≫ g :=
      Functor.Elements.hom_ext (mul_inv_eq_iff_eq_mul.mp ht).symm
    exact ⟨ObjectProperty.homMk ⟨g, square⟩, Functor.Elements.hom_ext rfl⟩
  have ess : (readTwist σ τ he).EssSurj := by
    constructor
    intro z
    let x := ActionCategory.objEquiv P M z.back.point
    let s : (actionFrobenius σ τ he).obj x ⟶ x := ⟨z.back.twist, z.back.fixed⟩
    refine ⟨IsoAlgebra.mk x (asIso s), ⟨eqToIso ?_⟩⟩
    exact (ActionCategory.objEquiv P _).apply_symm_apply z
  exact ⟨faithful, full, ess⟩

/-- Twists give the weighted count of fixed structures upstairs when the
projection to the action groupoid is full, essentially surjective and has
finite inertia kernels. -/
theorem coarseTwists : CoarseTwistsStatement.{u, v, t, r, w} := by
  intro P _ M _ σ τ he
  have equiv := readTwist_isEquivalence σ τ he
  refine ⟨equiv, ?_⟩
  intro C _ _ π _ _ hπ F e h
  let E := (readTwist σ τ he).asEquivalence
  obtain ⟨h', mass⟩ :=
    fixedGroupoidMass.{t, r, v, u, w} C _ π hπ F _ e (h.of_equivalence E)
  refine ⟨h', ?_⟩
  intro K _ _ a
  exact (mass K (a.pullback E.functor)).trans (weightedCard_pullback E h a)

end Langlands.Ngo.Counting
