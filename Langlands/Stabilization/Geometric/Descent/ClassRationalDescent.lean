import Langlands.Stabilization.Geometric.Descent.MassLabel

/-! # Rational descent from the orbital classes of one label -/

open Langlands.Global Filter
open scoped Classical

namespace Langlands.Stabilization.Geometric.Descent

open CentralPeriod TrivialQuotient MeasuredOrbit

/-- A criterion for both noncentral rational sums using the raw projection at
orbital classes above the given label. Both coefficients vanish if no rational
lift has a bounded representative. -/
def ClassRationalDescentStatement : Prop :=
  DescendantLevelsStatement.{0} → UnipotentRawProjectionStatement.{0,0,0,0,0} →
  InvariantLeviTransportStatement → DescendantDimensionStatement.{0} →
  ∀ {F : Type} [Field F] [NumberField F] {G Q : GlobalKGroup F} (q : GlobalCentralExtension G Q),
    ∀ᶠ S : Finset (Place F) in atTop,
    ∀ {ζ : q.globalKernel.Character} {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}
      {M : CoefficientSystem.{0,0,0,0} F} (W : M.Resolved) (N : W.RawFamilies)
      {C : CoefficientFamilies.{0,0,0,0} D}
      (h : (⟨G, q.globalKernel, ζ, S, T, D, C⟩ : CoefficientCase F) ∈ W.cases),
      let Y := EllipticCase.toCoefficientCase ⁻¹' W.cases
      InductionHypothesis G (strictCases G Y) →
      (¬ G.toMultipleGroup.IsQuasiSplit →
        ∃ (H R : GlobalKGroup F) (r : GlobalCentralExtension H R) (ξ : r.globalKernel.Character)
          (U : GeometricTests ξ S) (V : GeometricTests (globalCharacter H) S)
          (E : DistributionBasis ξ S U) (B : DistributionBasis (globalCharacter H) S V)
          (l : GlobalCentralExtension H G) (A : EllipticTransport M D E)
          (Z : ZExtensionReduction (q := q) (r := r) l A)
          (P : CentralPeriod ξ S) (m : P.Volume) (v : LiftVolume m)
          (J : CharacterReduction (q := r) M v B E),
          C = A.left W.b ∧
          (∀ i, (H.component i).derivedDimension = (G.component (l.index i)).derivedDimension) ∧
          Z.HasTraceSystem W.b ∧ J.ProjectionData W.b Y ∧
          (¬ H.toMultipleGroup.IsQuasiSplit → H.toMultipleGroup.SimplyConnectedDerived →
            ∀ t ∈ (J.plain W.b).ΓEell, B.admissibleΓ t → ¬ CentralΓ (globalExtension H) B t →
              ∃ L : MeasuredSystem (q := globalExtension H) W (J.plain W.b) t
                rationalComponentRatio unipotentBounded, SingleDescent L.sum (J.plain W.b))) →
      ∀ a ∈ C.ΓEell, ¬ CentralΓ q D a → D.admissibleΓ a →
        (N.a h).AgreesOver (q := q) a (N.K h) → SystemCover N h (D.semisimple a).asOrbital →
        (∀ b : ζ.OrbitalClass S, D.orbital b = a → LiftSum N h b) →
        C.aEndEll a = C.aEll a ∧
        ((∀ d : RationalFibre q (D.semisimple a), IsEmpty (RationalFibre.BoundedRep (N.K h) d)) →
          C.aEll a = 0 ∧ C.aEndEll a = 0) ∧
        ∃! g : RationalFibre q (D.semisimple a) → ℂ,
          (Function.support g).Finite ∧
          (∀ d, IsEmpty (RationalFibre.BoundedRep (N.K h) d) → g d = 0) ∧
          (∀ d, Nonempty (RationalFibre.BoundedRep (N.K h) d) →
            ∃ X : Presentation N h d, X.X.ComponentSum a (g d) (g d)) ∧
          (∀ d (X : Presentation N h d) (x y : ℂ),
            X.X.ComponentSum a x y ↔ x = g d ∧ y = g d) ∧
          (a ∉ D.Γell → g = 0) ∧
          ∀ f : RationalFibre q (D.semisimple a) → ℂ,
            (∀ d, Nonempty (RationalFibre.BoundedRep (N.K h) d) → f d = g d) →
            HasRationalSum (N.K h) (D.semisimple a) f (C.aEll a) ∧
            HasRationalSum (N.K h) (D.semisimple a) f (C.aEndEll a)

end Langlands.Stabilization.Geometric.Descent
