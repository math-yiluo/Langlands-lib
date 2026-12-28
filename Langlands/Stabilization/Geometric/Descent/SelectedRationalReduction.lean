import Langlands.Stabilization.Geometric.Descent.OrbitSelection
import Langlands.Stabilization.Geometric.Descent.RationalReduction

/-! # Reduction of (2.8) for freely chosen noncentral orbit terms -/

open Langlands.Global Filter
open scoped Classical

namespace Langlands.Stabilization.Geometric.Descent

open CentralPeriod TrivialQuotient

/-- A sufficient criterion for the noncentral rational formula with arbitrary
orbit choices. The reduction uses (1.8) only at noncentral labels upstairs
and only for a non-quasi-split group. -/
def SelectedRationalReductionStatement : Prop :=
  DescendantLevelsStatement.{0} → UnipotentRawProjectionStatement.{0,0,0,0,0} →
  InvariantLeviTransportStatement → DescendantDimensionStatement.{0} →
  ∀ {F : Type} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    (q : GlobalCentralExtension G Q), ∀ᶠ S : Finset (Place F) in atTop,
    ∀ {H R : GlobalKGroup F} {r : GlobalCentralExtension H R}
      {ζ : q.globalKernel.Character} {ξ : r.globalKernel.Character}
      {T : GeometricTests ζ S} {U : GeometricTests ξ S} {V : GeometricTests (globalCharacter H) S}
      {D : DistributionBasis ζ S T} {E : DistributionBasis ξ S U}
      {B : DistributionBasis (globalCharacter H) S V}
      {M : CoefficientSystem.{0,0,0,0} F} (W : M.Resolved) (N : W.RawFamilies)
      (l : GlobalCentralExtension H G) (A : EllipticTransport M D E)
      (Z : ZExtensionReduction (q := q) (r := r) l A)
      {P : CentralPeriod ξ S} {m : P.Volume} {v : LiftVolume m}
      (J : CharacterReduction (q := r) M v B E),
      let Y := EllipticCase.toCoefficientCase ⁻¹' W.cases
      let C := A.left W.b
      let h : (⟨G, q.globalKernel, ζ, S, T, D, C⟩ : CoefficientCase F) ∈ W.cases :=
        ⟨⟨_, A.src⟩, rfl⟩
      InductionHypothesis G (strictCases G Y) →
      (¬ G.toMultipleGroup.IsQuasiSplit →
        (∀ i, (H.component i).derivedDimension = (G.component (l.index i)).derivedDimension) ∧
        Z.HasTraceSystem W.b ∧ J.ProjectionData W.b Y) →
      (¬ H.toMultipleGroup.IsQuasiSplit → H.toMultipleGroup.SimplyConnectedDerived →
        ∀ t ∈ (J.plain W.b).ΓEell, B.admissibleΓ t → ¬ CentralΓ (globalExtension H) B t →
          ∃ L : MeasuredSystem (q := globalExtension H) W (J.plain W.b) t
            rationalComponentRatio unipotentBounded, SingleDescent L.sum (J.plain W.b)) →
      ∀ a ∈ C.ΓEell, ¬ CentralΓ q D a → RationalOrbitData N h a →
        let terms := fun g : RationalFibre q (D.semisimple a) → ℂ =>
          OrbitSelection N h (e := a) (fun _ => True) g
        (∃! g, terms g ∧ ∀ d, IsEmpty (RationalFibre.BoundedRep (N.K h) d) → g d = 0) ∧
        ∀ g, terms g → HasRationalSum (N.K h) (D.semisimple a) g (C.aEndEll a)

end Langlands.Stabilization.Geometric.Descent
