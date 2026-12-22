import Langlands.Stabilization.Ordinary.Local.CentralOrbitalDetection

/-! # Central approximation by ambient-regular Levi points at every place -/

open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric Langlands.GroupScheme
open scoped CategoryTheory.MonObj

set_option autoImplicit false
universe s

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology

/-- Ambient strong regularity gives a central approach set for any continuous
class parameter, component by component, at infinite and finite places. -/
def LeviCentralApproachStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : Place F) (H : LocalTestData v)
    (G : H.I → Component (AtPlace F v)) (j : ∀ i, (H.C i).G ⟶ (G i).G),
    (∀ i, ∃ χ : (Gm (Spec (CommRingCat.of (AtPlace F v)))).toGrp ⟶ (G i).G,
      (Dynamic.centralizer χ).IsRepresentedBy (j i)) →
    ∀ (Y : Type s) [TopologicalSpace Y] (p : H.Index → Y),
    (∀ i, Continuous (fun a : H.Reg i => p ⟨i, a⟩)) →
    CentralApproach H p {a | (G a.1).StronglyRegular (rationalPoints.map (j a.1) a.2.val)}

end Langlands.Stabilization.Ordinary.Local
