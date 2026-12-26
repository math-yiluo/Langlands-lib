import Langlands.Stabilization.Local.Weighted.CentralComparison
import Langlands.Stabilization.Local.TwistedRows

/-! # Common regular points in the equisingular domain -/

noncomputable section
open CategoryTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances

/-- Factorization of the full ambient centralizer and support of the
normalized Levi orbital form on its rational equisingular class. -/
def TwistedEquisingularStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F} (L : SourceLevi X M),
    (∀ p : L.L.regular, ∀ R : RegularModel X.α (L.L.ambient p).val,
      ∃ k : R.Z ⟶ M.G, k ≫ L.L.levi ≫ L.L.incl = R.i) ∧
    (∀ p : L.L.regular,
      let O := {x | (rationalTwist M.α).IsConjugate ⊤ p.val.val x}
      EquisingularClass L false O ∧ M.tests.eval p.val ∈ sourceOver M O) ∧
    regularSpan M.tests L.L.regular ≤ equisingularSupport L

end Langlands.Stabilization.Local.Twisted
