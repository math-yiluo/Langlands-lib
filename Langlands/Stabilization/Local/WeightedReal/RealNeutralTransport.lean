import Langlands.Stabilization.Local.WeightedReal.Equisingular

/-! # Transport of the real neutral denominator and the orbital image -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy SimultaneousTransfer Langlands.QuotientIntegration
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- Conjugation transports neutral algebraic centralizers and the resulting
orbital images for compatible measures at any real twisted point. -/
def RealNeutralTransportStatement
    {M : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] (τ : M ≅ M) (p y : rationalPoints M)
    (C : RealCentralizer τ p) (C' : RealCentralizer τ ((rationalTwist τ).conj y p)) : Prop :=
  let B := rationalTwist τ
  let q := B.conj y p
  let h := (schemeCentralizer M τ p C.Z C.i C.represents).2.1
  let h' := (schemeCentralizer M τ q C'.Z C'.i C'.represents).2.1
  (∃ a : identityComponent C'.Z ≅ identityComponent C.Z,
    a.hom ≫ identityComponentι C.Z ≫ C.i =
      (identityComponentι C'.Z ≫ C'.i) ≫ (M.innerIso y).hom) ∧
  ∃ e : neutralPoints C.i ≃ₜ* neutralPoints C'.i,
    (∀ c, (e c).val = y⁻¹ * c.val * y) ∧
    ∀ (dm : Measure (rationalPoints M)) [dm.IsHaarMeasure]
      (m : OrbitMeasure dm (neutralPoints C.i)) (n : OrbitMeasure dm (neutralPoints C'.i)),
      MeasurePreserving e m.dh n.dh →
        m.ν.map (cosetOrbit B p h) = n.ν.map (cosetOrbit B q h')

#check RealNeutralTransportStatement

end Langlands.Stabilization.Local.WeightedReal
