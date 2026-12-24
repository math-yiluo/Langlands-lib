import Langlands.Stabilization.Local.Weighted.GermConsequences

/-! # Ambient regular orbital evaluations in the equisingular germ domain -/

open CategoryTheory Filter Topology Langlands.GroupScheme Langlands.Endoscopy
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- Common regular points have equisingular rational classes. Their orbital evaluations
are admissible for both the regular identity and the equisingular expansions. -/
def RegularEquisingularStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X M : SourceSpace F) (L : SourceLevi X M),
    (∀ i : Regular M.α, i ∈ L.L.regular →
      let O := {x | (rationalTwist M.α).IsConjugate ⊤ i.val x}
      EquisingularClass L false O ∧ M.tests.eval i ∈ sourceOver M O ∧
      M.tests.eval i ∈ regularGeom L ∧ M.tests.eval i ∈ equisingularSupport L) ∧
    ∀ D : GermCentre M, Tendsto M.tests.eval
      (regularNear M.tests D.index {D.c} ⊓ 𝓟 L.L.regular) (D.near (equisingularSupport L))

end Langlands.Stabilization.Ordinary.Local
