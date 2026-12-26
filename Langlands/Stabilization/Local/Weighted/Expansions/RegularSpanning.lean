import Langlands.Stabilization.Local.Weighted.SourceStability

/-! # Spanning by regular orbital evaluations with prescribed support -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted.Expansions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u

/-- For a unitary character, every invariant class functional supported on a
finite union of strongly regular Levi orbits is a linear combination of the
normalized evaluations at the given representatives. -/
def RegularSpanningStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F} (L : SourceLevi X M),
    (∀ g, ‖(M.D.ω g : ℂ)‖ = 1) →
    (∀ S : Set L.L.regular, S.Finite →
      onSet (A := M.tests) (schwartzBruhatSubmodule (rationalPoints M.G)).subtype id
        (regularOrbits L S) = Submodule.span ℂ ((fun p : L.L.regular => M.tests.eval p.val) '' S)) ∧
    regularGeom L = Submodule.span ℂ (Set.range fun p : L.L.regular => M.tests.eval p.val)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.RegularSpanningStatement
