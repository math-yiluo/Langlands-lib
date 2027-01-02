import Langlands.Stabilization.Local.WeightedReal.RealAuxiliaryImage
import Langlands.Endoscopy.GeometricTransfer.ArchAuxiliaryQuotient

/-! # Ordinary orbital generators under a change of real auxiliary data -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy Langlands.QuotientIntegration
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean ArchIntegrals
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- The integral on a neutral quotient evaluated directly on a test of
compact support modulo the auxiliary centre. -/
def realAuxiliaryOrbit (Y : SmoothTarget ℝ) (C : ∀ p, RealCentralizer Y.J.α p)
    (t : OrbitalDatum (realNeutral C)) (g : (aux Y.S Y.J.V).tests) : ℂ :=
  ∫ x, weightedOrbit (rationalTwist Y.J.α) t.point (realNeutral_le C t.point) 1 g.val x
    ∂t.orbit.ν

/-- Comparison of measured neutral quotients at arbitrary points. The multiplier
on corresponding conjugates has one constant value. -/
def RealNeutralLink (Y Z : SmoothTarget ℝ) (A : Glue Y.S Z.S Y.J.V Z.J.V)
    (C : ∀ p, RealCentralizer Y.J.α p) (D : ∀ p, RealCentralizer Z.J.α p)
    (t : OrbitalDatum (realNeutral C)) (s : OrbitalDatum (realNeutral D)) : Prop :=
  ∃ (a : ℂˣ) (u : LeftQuotient (realNeutral C t.point) ≃ᵐ LeftQuotient (realNeutral D s.point)),
    MeasurePreserving u t.orbit.ν s.orbit.ν ∧
    ∀ x : rationalPoints Y.J.G, ∃ y : rationalPoints Z.J.G,
      u (Quotient.mk _ x) = Quotient.mk _ y ∧
      A.base (Y.E.project ((rationalTwist Y.J.α).conj x t.point)) =
        Z.E.project ((rationalTwist Z.J.α).conj y s.point) ∧
      A.weight ((rationalTwist Y.J.α).conj x t.point) ((rationalTwist Z.J.α).conj y s.point) = a

set_option maxHeartbeats 3000000 in
/-- Germ projection of the ordinary orbital subspace and its comparison in
MW V.2.1 (1), assuming compact orbital descent and measured orbit links. -/
def RealAuxiliaryOrbitalChangeStatement : Prop :=
  Transfer.Archimedean.CentralAverageStatement.{0} →
  ∀ (h : Transfer.Archimedean.OrbitalStatement.{0})
    (Y : SmoothTarget ℝ) (dc : Measure (rationalPoints Y.E.C.toGrp)) [dc.IsHaarMeasure]
    (C : ∀ p, RealCentralizer Y.J.α p)
    (hi : RealOrbitalIntegrable Y.J.V (auxiliarySource Y.S) C),
    let E := auxiliarySource Y.S
    let B := upstairs Y.S Y.J.V (stable_converges Y.S Y.J.V h)
    let I := realAuxiliaryImage h Y (realOrbital Y.J.V E C h hi)
    (∀ t, (realArchOrbital Y.J.V E h).tests.kernel ≤
      LinearMap.ker (realOrbitForm Y.J.V E C hi t)) →
    (∀ ρ : B.Q →L[ℂ] ℂ,
      ρ ∈ I ↔ (fun g => ρ (B.proj g)) ∈ Submodule.span ℂ (Set.range (realAuxiliaryOrbit Y C))) ∧
    ∀ (Z : SmoothTarget ℝ) (dc' : Measure (rationalPoints Z.E.C.toGrp)) [dc'.IsHaarMeasure]
      (D : ∀ p, RealCentralizer Z.J.α p)
      (hj : RealOrbitalIntegrable Z.J.V (auxiliarySource Z.S) D)
      (A : Glue Y.S Z.S Y.J.V Z.J.V),
      let F := auxiliarySource Z.S
      let P := upstairs Z.S Z.J.V (stable_converges Z.S Z.J.V h)
      let L := RealNeutralLink Y Z A C D
      (∀ s, (realArchOrbital Z.J.V F h).tests.kernel ≤
        LinearMap.ker (realOrbitForm Z.J.V F D hj s)) →
      (∀ t, ∃ s, L t s) → (∀ s, ∃ t, L t s) →
      ∀ (ρ : B.Q →L[ℂ] ℂ) (σ : P.Q →L[ℂ] ℂ),
        (∀ g, ρ (B.proj g) = σ (P.proj (A.tests g))) →
        (ρ ∈ I ↔ σ ∈ realAuxiliaryImage h Z (realOrbital Z.J.V F D h hj))

#check realAuxiliaryOrbit
#check RealNeutralLink
#check RealAuxiliaryOrbitalChangeStatement

end Langlands.Stabilization.Local.WeightedReal
