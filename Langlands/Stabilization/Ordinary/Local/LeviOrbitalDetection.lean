import Langlands.Stabilization.Ordinary.Local.CentralOrbitalDetection
import Langlands.Stabilization.Geometric.MultipleHom

/-! # Detection of Levi orbital germs on the ambient strongly regular locus -/

open CategoryTheory Langlands.Global Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric Langlands.GroupScheme
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj

set_option autoImplicit false
universe s

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology

/-- Strongly regular points of the ambient group detect the invariant and
stable orbital germs in a rational Levi, at every place. -/
def LeviOrbitalDetectionStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : Place F) (H : LocalTestData v)
    (G : H.I → Component (AtPlace F v)) (j : ∀ i, (H.C i).G ⟶ (G i).G),
    (∀ i, IsLeviIn (j i)) → ∀ (m : H.Measures) (hc : m.Converges), m.Coherent →
    ∀ (Y : Type s) [TopologicalSpace Y] (p : H.Index → Y),
    (∀ i, Continuous (fun a : H.Reg i => p ⟨i, a⟩)) → ∀ c : Y,
      let R := {a : H.Index | (G a.1).StronglyRegular (rationalPoints.map (j a.1) a.2.val)}
      Detects (m.tests hc) (classFilter p c) R ∧
      ∀ T : ∀ i (a : H.Reg i), H.Representatives i a,
        Detects (m.stableTests hc T) (classFilter p c) R

end Langlands.Stabilization.Ordinary.Local
