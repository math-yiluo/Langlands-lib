import Langlands.Stabilization.Geometric.Descent.InductionExtension
import Langlands.Stabilization.Geometric.Descent.StrictReduction

/-! # Reduction of the noncentral assertions to the simply connected case -/

open Langlands.Global
open scoped Classical

namespace Langlands.Stabilization.Geometric.Descent

open CentralPeriod TrivialQuotient

/-- A sufficient criterion for Proposition 2.1 using local interpolation
on exceptional test pairs. At the identity extension the inputs from
Theorem 1.1 are (1.8) and the final support assertion. -/
def NoncentralReductionStatement : Prop :=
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
    Z.HasTraceSystem W.b →
    J.ProjectionData W.b Y →
    (H.toMultipleGroup.SimplyConnectedDerived →
      (∀ a ∈ (J.plain W.b).ΓEell, B.admissibleΓ a →
        ∃ L : MeasuredSystem (q := globalExtension H) W (J.plain W.b) a
          rationalComponentRatio unipotentBounded, SingleDescent L.sum (J.plain W.b)) ∧
      ∀ h, ∀ d ∈ (J.plain W.b).ΔEell, B.admissibleΔE d →
        ¬ CentralΔE (globalExtension H) B d → d ∉ (J.plain W.b).Δell →
        (J.plain W.b).bEll h d = 0) →
    NoncentralComparison q (A.left W.b) ∧
      ((A.left W.b).EllipticComparison ↔ CentralComparison q (A.left W.b))

end Langlands.Stabilization.Geometric.Descent
