import Langlands.Stabilization.Geometric.Descent.InductionExtension
import Langlands.Stabilization.Geometric.Descent.StrictReduction
import Langlands.Stabilization.Geometric.Descent.RationalAtCentre

/-! # Reduction of rational descent to the simply connected formula -/

open Langlands.Global
open scoped Classical

namespace Langlands.Stabilization.Geometric.Descent

open CentralPeriod TrivialQuotient

/-- A criterion for (2.8) at all admissible extended elliptic labels.
For the non-quasi-split branch the only part of Theorem 1.1 used here
is (1.8) on the extension with trivial central data. -/
def RationalReductionStatement : Prop :=
  InvariantLeviTransportStatement → DescendantDimensionStatement.{0} →
  ∀ {F : Type} [Field F] [NumberField F] {G H Q R : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {r : GlobalCentralExtension H R}
    {ζ : q.globalKernel.Character} {ξ : r.globalKernel.Character}
    {T : GeometricTests ζ S} {U : GeometricTests ξ S} {V : GeometricTests (globalCharacter H) S}
    {D : DistributionBasis ζ S T} {E : DistributionBasis ξ S U}
    {B : DistributionBasis (globalCharacter H) S V}
    {M : CoefficientSystem.{0,0,0,0} F} (W : M.Resolved)
    (l : GlobalCentralExtension H G) (A : EllipticTransport M D E)
    (Z : ZExtensionReduction (q := q) (r := r) l A)
    {P : CentralPeriod ξ S} {m : P.Volume} {v : LiftVolume m}
    (J : CharacterReduction (q := r) M v B E)
    (X : Set (EllipticCase.{0,0,0,0} F)),
    let Y := EllipticCase.toCoefficientCase ⁻¹' W.cases
    InductionHypothesis G X →
    (∀ i, (H.component i).derivedDimension = (G.component (l.index i)).derivedDimension) →
    (∀ e ∈ Y, StrictlySmaller e.group H → e ∈ X) →
    (¬ G.toMultipleGroup.IsQuasiSplit → Z.HasTraceSystem W.b ∧ J.ProjectionData W.b Y ∧
      (H.toMultipleGroup.SimplyConnectedDerived →
        ∀ t ∈ (J.plain W.b).ΓEell, B.admissibleΓ t →
          ∃ L : MeasuredSystem (q := globalExtension H) W (J.plain W.b) t
            rationalComponentRatio unipotentBounded, SingleDescent L.sum (J.plain W.b))) →
    ∀ a ∈ (A.left W.b).ΓEell, D.admissibleΓ a →
      ∀ L : MeasuredSystem (q := q) W (A.left W.b) a rationalComponentRatio unipotentBounded,
        (CentralΓ q D a → L.CentralData) → L.sum.EndoscopicDescent (A.left W.b)

end Langlands.Stabilization.Geometric.Descent
