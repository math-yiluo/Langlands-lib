import Langlands.Stabilization.Geometric.Descent.DerivedDescent
import Langlands.Stabilization.Geometric.Descent.StableBoundedCentre
import Langlands.Stabilization.Geometric.Descent.StrictReduction

/-! # Reduction of the two normalizations of stable descent -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.Descent

/-- A criterion for (2.9) at a stable elliptic label. Noncentral descent
 uses a common quotient and projected expansions on separating tests.
 In the central case it suffices to have translation and bounded support. -/
def StableReductionStatement : Prop :=
  InvariantLeviTransportStatement → DescendantDimensionStatement.{0} →
  ∀ {F : Type} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {r : GlobalCentralExtension H Q}
    {ζ : q.globalKernel.Character} {ξ : r.globalKernel.Character}
    {T : GeometricTests ζ S} {U : GeometricTests ξ S}
    {D : DistributionBasis ζ S T} {E : DistributionBasis ξ S U}
    {M : CoefficientSystem.{0,0,0,0} F} (W : M.Resolved)
    (l : GlobalCentralExtension H G) (A : EllipticTransport M D E)
    (Z : ZExtensionReduction (q := q) (r := r) l A)
    (I : Set (EllipticCase.{0,0,0,0} F)) (R : QuotientChoices Q),
    InductionHypothesis G I →
    ∀ e ∈ (A.left W.b).Δell, D.admissibleΔE e → ∀ (B : StableBase D e)
      (Y : StableSum W (A.left W.b) B),
    (CentralΔE q D e → Nonempty Y.CentralData) →
    (¬ CentralΔE q D e →
      (∀ i, (H.component i).derivedDimension = (G.component (l.index i)).derivedDimension) ∧
      ∃ L : StableExtension Z Y,
        Nonempty (L.upper.NoncentralData (strictCases H I) R) ∧
        (Nonempty (Y.QuotientComparison R) ∨ Nonempty (L.upper.QuotientComparison R))) →
    Y.Formula ∧ Y.QuotientFormula R

end Langlands.Stabilization.Geometric.Descent
