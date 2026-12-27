import Langlands.Stabilization.Local.TwistedConditional
import Langlands.Stabilization.Local.Weighted.OrbitTransportStatement
import Langlands.Stabilization.Local.Weighted.OrbitCharacterStatement

/-! # The compact transfer sum on the regular geometric space -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe v w

def TwistedRegularTransferStatement : Prop :=
  OrbitTransportLaws.{v} → OrbitCharacterLaws.{v} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} {C : ComparisonInputs t L}
    {N : Type} [PartialOrder N] [OrderBot N] [OrderTop N] [Fintype N]
    {G : N → SourceSpace F} {U : ∀ g, SourceLevi (G g) M}
    {D : PointFamily.{v} U} {S : CompactSystem (fun g => (G g).tests)}
    {H : PointLaws D S} {P : PointMeasures D} {O : OrdinaryMaps H}
    {A : StableCoordinates M} (R : MeasuredPair.{v,w} C A P O),
    ∃ J : C.E.rows, R.family.Evaluates J ∧
      (∀ d : sourceGeom M, d.val ∈ regularGeom L →
        (∃ W : Set A.param.T, W.Finite ∧
          W ⊆ Set.range (fun p : L.L.regular => A.coord.index p.val) ∧
          ∃ b : C.E.inputs, C.E.transfer b = d.val ∧
            ∀ i, StableSupport (C.E.levi i).Y (b i) ((R.labels i).value ⁻¹' W)) ∧
        Function.HasFiniteSupport (fun a => d.val.comp ((sourceChart M).component a)) ∧
        ∀ b : C.E.inputs, R.labels.Carries R.locus b → C.E.transfer b = d.val →
          ∀ f, C.E.integral C.stable d.val f - C.invariant.integral d.val f =
            C.E.weighted J b f - P.compact S ⊤ d (R.top f) +
              (∑ᶠ a, d.val.comp ((sourceChart M).component a)) (R.difference f)) ∧
      (R.thetaE = R.theta →
        (EndoscopicWeightedIdentityRegular C ↔
          ∀ d : sourceGeom M, d.val ∈ regularGeom L →
            ∀ b : C.E.inputs, R.labels.Carries R.locus b → C.E.transfer b = d.val →
              C.E.weighted J b = (P.compact S ⊤ d).comp R.top.toLinearMap))

end Langlands.Stabilization.Local.Twisted
