import Langlands.Correspondence.Laumon.NearbyGenericFibre
import WeilConjectures.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.Algebra
import WeilConjectures.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.BaseChange

/-!
# Lifts to the algebraic closure of the separable generic closure

The separable generic closure `Ω_s = endGenericClosure k` is separably closed
(`isSepClosed_endGenericClosure`), so its algebraic closure `Ω_a = algebraicGenericClosure k` is
purely inseparable over it. The module proves the first part of
`NearbyGenericFibreComparisonStatement`: every `σ ∈ Gal(Ω_s/K')` has exactly one lift to a ring
map `Ω_a →+* Ω_a` (`existsUnique_algebraicGenericClosure_lift`). It also proves that
`Spec Ω_a ⟶ Spec Ω_s` is a universal homeomorphism, and so is its base change
`algebraicGenericFibreMap ι f` (`isPullback_algebraicGenericFibreMap`); the invertibility of the
generic-fibre comparison rests on this.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

variable {k : Type u} [Field k]

variable (k) in
/-- The separable generic closure `Ω_s` is separably closed. -/
theorem isSepClosed_endGenericClosure : IsSepClosed (endGenericClosure k) :=
  (separableClosure.isSepClosure (endField k) (SeparableClosure (LaurentSeries k))).sep_closed

variable (k) in
/-- `Ω_a` is torsion-free as a module over the field `Ω_s`. -/
instance isTorsionFree_algebraicGenericClosure :
    Module.IsTorsionFree (endGenericClosure k) (algebraicGenericClosure k) :=
  DivisionSemiring.to_moduleIsTorsionFree

variable (k) in
/-- `Ω_a` is an algebraic closure of `Ω_s`. -/
instance isAlgClosure_algebraicGenericClosure :
    IsAlgClosure (endGenericClosure k) (algebraicGenericClosure k) where
  isAlgClosed := AlgebraicClosure.isAlgClosed (endGenericClosure k)
  isAlgebraic := AlgebraicClosure.isAlgebraic (endGenericClosure k)

variable (k) in
/-- `Ω_a` is purely inseparable over `Ω_s`. -/
instance isPurelyInseparable_algebraicGenericClosure :
    IsPurelyInseparable (endGenericClosure k) (algebraicGenericClosure k) :=
  haveI := isSepClosed_endGenericClosure k
  haveI : Algebra.IsAlgebraic (endGenericClosure k) (algebraicGenericClosure k) :=
    (isAlgClosure_algebraicGenericClosure k).isAlgebraic
  Algebra.IsAlgebraic.isPurelyInseparable_of_isSepClosed

/-- Every arithmetic automorphism `σ` of `Ω_s` has exactly one lift to a ring map `Ω_a →+* Ω_a`. -/
theorem existsUnique_algebraicGenericClosure_lift (σ : Gal(endGenericClosure k/endField k)) :
    ∃! τ : algebraicGenericClosure k →+* algebraicGenericClosure k,
      τ.comp (algebraMap (endGenericClosure k) (algebraicGenericClosure k)) =
        (algebraMap (endGenericClosure k) (algebraicGenericClosure k)).comp σ.toRingHom := by
  have h := IsAlgClosure.equivOfEquiv_comp_algebraMap (algebraicGenericClosure k)
    (algebraicGenericClosure k) σ.toRingEquiv
  refine ⟨_, h, fun τ hτ => ?_⟩
  exact IsPurelyInseparable.injective_comp_algebraMap (endGenericClosure k)
    (algebraicGenericClosure k) (algebraicGenericClosure k) (hτ.trans h.symm)

variable (k) in
/-- `Spec Ω_a ⟶ Spec Ω_s` is a universal homeomorphism. -/
instance isUniversalHomeomorphism_genericClosureInclusion :
    IsUniversalHomeomorphism (genericClosureInclusion k) :=
  Algebra.IsUniversalHomeomorphism.isUniversalHomeomorphism

variable {A : Type u} [CommRing A] (ι : A →+* endStrictRing k) {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A))

/-- The map of geometric generic fibres is the base change of `Spec Ω_a ⟶ Spec Ω_s` along the
projection `traitNearbyGeneric ι f ⟶ Spec Ω_s`. -/
theorem isPullback_algebraicGenericFibreMap :
    IsPullback (pullback.snd _ _) (algebraicGenericFibreMap ι f) (genericClosureInclusion k)
      (pullback.snd _ _) := by
  refine IsPullback.of_bot ?_ (pullback.lift_snd _ _ _).symm
    (IsPullback.of_hasPullback _ _).flip
  rw [algebraicGenericFibreMap_fst, genericClosureInclusion_comp]
  exact (IsPullback.of_hasPullback _ _).flip

/-- The map of geometric generic fibres is a universal homeomorphism. -/
instance isUniversalHomeomorphism_algebraicGenericFibreMap :
    IsUniversalHomeomorphism (algebraicGenericFibreMap ι f) :=
  IsUniversalHomeomorphism.of_isPullback (isPullback_algebraicGenericFibreMap ι f)

end Langlands.Henniart.Laumon
