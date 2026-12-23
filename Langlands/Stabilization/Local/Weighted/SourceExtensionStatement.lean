import Langlands.Stabilization.Local.Weighted.SourceExtension

/-! # Restricting geometric distributions on the actual twisted source -/

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm HarmonicAnalysis
open scoped CategoryTheory.MonObj Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe u

/-- MW II.1.6. Restriction is bijective on distributions with finite rational
orbit support. Every such extension is determined by finitely many heights. -/
def SourceExtensionLaws : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (A : SourceSpace F),
    let C := twistedHeight A.α
    let O := sourceChart A
    Function.Bijective (restrictGeom A) ∧
    (∀ δ : almostGeom A, FiniteComponents O δ.val) ∧
    (∀ (δ : almostGeom A) (S : Set (rationalPoints A.G)),
      δ.val ∈ almostOn A S ↔ (restrictGeom A δ).val ∈
        onSet (A := A.tests) (schwartzBruhatSubmodule (rationalPoints A.G)).subtype id S) ∧
    (∀ T : sourceGeom A, ∃! U : Dist O.almost,
      FiniteComponents O U ∧ U.comp O.ofCompact = T.val) ∧
    (∀ p : Regular A.α, O.almost.eval p ∈ almostGeom A ∧
      (O.almost.eval p).comp O.ofCompact = A.tests.eval p ∧
      ∀ (f : C.ac) (g : SchwartzBruhat (rationalPoints A.G)),
        (∀ x, C.height x = C.height p.val → g x = f.val x) →
        O.almost.eval p (O.almost.classOf f) = A.D.normalized A.d p g)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.SourceExtensionLaws
