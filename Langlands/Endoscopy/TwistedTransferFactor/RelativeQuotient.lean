import Langlands.Endoscopy.TwistedTransferFactor.SourcePairing

/-! # Comparing dual cycles through a common quotient torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SimultaneousTransfer TransferFactor Principal
open LocalDuality CentreLattice CentralPairing
universe u
attribute [local instance] pointsTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
local notation "K" => AlgebraicClosure F

namespace RelativeQuotient

variable (Q : CommGroupScheme (Spec (CommRingCat.of F)))

abbrev Dual := Points (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj Q))

abbrev parameters := TorusComplex.parameters (Γ := WeilSide F) (A' := Dual Q)
  (SourceTorus.onDual (weilProjection F)
  (cocharacterLattice.galoisRepresentation F K Q))

/-- Extension of an affine point of the quotient to the geometric field. -/
def extend (d : Lie.AffinePoints Q.toGrp F) : BarPoints Q.toGrp :=
  Lie.affineMap Q.toGrp (Algebra.ofId F K) d

end RelativeQuotient

/-- A map from the relative geometric complex to the point complex of Q, with an
adjoint inclusion of dual parameters and the classical normalization on Q. -/
structure RelativeQuotient (p : PairingTerm F) (Q : CommGroupScheme (Spec (CommRingCat.of F)))
    (pair : TorusPairingFamily F K (WeilSide F)) where
  torus : IsTorus Q.toGrp
  project : p.X.Map (SourceTorus.torusPointsComplex Q)
  includeDual : (RelativeQuotient.parameters Q).Map p.Y
  toral : (SourceTorus.torusPointsComplex Q).Pairing (RelativeQuotient.parameters Q)
  natural : TorusComplex.Natural project includeDual p.pairing toral
  classical : ∀ (d : Lie.AffinePoints Q.toGrp F) δ,
    (RelativeQuotient.parameters Q).IsCycle (δ, 1) →
    toral.pair (1, RelativeQuotient.extend Q d) (δ, 1) = pair Q δ (Abelianization.of d)

/-- A change of dual cycle with the same second coordinate can be tested on a common
quotient when the pointwise change belongs to the embedded dual torus. -/
def RelativeQuotientStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (p : PairingTerm F)
    [TopologicalSpace p.Sdual] [IsTopologicalGroup p.Sdual]
    {Q : CommGroupScheme (Spec (CommRingCat.of F))}
    {pair : TorusPairingFamily F (AlgebraicClosure F) (WeilSide F)} (D : RelativeQuotient p Q pair),
    Topology.IsEmbedding D.includeDual.f₀ → Continuous p.dual.1 →
    ∀ d, D.project.push p.geometric = (1, RelativeQuotient.extend Q d) →
    ∀ y, p.Y.IsCycle y → Continuous y.1 → y.2 = p.dual.2 →
      (∀ w, y.1 w / p.dual.1 w ∈ D.includeDual.f₀.range) →
      (∃! δ : WeilSide F → RelativeQuotient.Dual Q,
        ∀ w, D.includeDual.f₀ (δ w) = y.1 w / p.dual.1 w) ∧
      ∀ δ, (∀ w, D.includeDual.f₀ (δ w) = y.1 w / p.dual.1 w) →
        (RelativeQuotient.parameters Q).IsCycle (δ, 1) ∧
        IsDualCocycle (weilProjection F) (cocharacterLattice.galoisRepresentation F (AlgebraicClosure F) Q) δ ∧
        y = p.dual * D.includeDual.push (δ, 1) ∧
        p.pairing.pair p.geometric y / p.pairing.pair p.geometric p.dual =
          pair Q δ (Abelianization.of d)

end Langlands.Endoscopy.TwistedTransferFactor
