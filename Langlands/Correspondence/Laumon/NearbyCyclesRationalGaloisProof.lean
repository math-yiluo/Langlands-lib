import Langlands.Correspondence.Laumon.NearbyCyclesGaloisStalk

/-!
# Proof of the arithmetic Galois action at the lift of a rational point

This module proves `RationalNearbyStalkGaloisStatement`: the action of the Galois group on the
coefficient complex of the stalk of the nearby cycles at the geometric lift of a rational point
of the special fibre is a left action. Both laws are the stalk laws of the module
`NearbyCyclesGaloisStalk`, applied to the ring maps of the residue field of the strict
henselization, which satisfy `strictResidueGalois 1 = id` and
`strictResidueGalois (σ * τ) = strictResidueGalois σ ∘ strictResidueGalois τ`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

/-- The arithmetic Galois action on the coefficient complex of the nearby stalk at the lift of
a rational point satisfies the unit and composition laws of a left action. -/
theorem rationalNearbyStalkGalois : RationalNearbyStalkGaloisStatement.{u} := by
  intro Λ _ _ k _ X f B x₀ hx₀
  refine ⟨?_, fun σ τ => ?_⟩
  · unfold rationalNearbyStalkAction
    refine @arithmeticNearbyStalkAction_eq_id_of_eq Λ (_) (_) k (_) (_) (_) (_) X f B
      (_) (_) (_) (_) (_) (_) ?_
    exact Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl)
  · unfold rationalNearbyStalkAction
    refine @arithmeticNearbyStalkAction_mul_of_eq Λ (_) (_) k (_) (_) (_) (_) X f B
      (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) ?_ (_) (_) (_)
    exact Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl)

end Langlands.Henniart.Laumon
