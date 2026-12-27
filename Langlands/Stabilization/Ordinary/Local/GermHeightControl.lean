import Langlands.Stabilization.Local.TwistedPerturbation
import Langlands.Stabilization.Local.Weighted.LeviHeight
import Langlands.Stabilization.Local.Weighted.GermConsequences

/-! # A single height component near a germ centre -/

open Filter Topology Langlands.GroupScheme
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local Langlands.Stabilization.Local.Weighted
open Langlands.Stabilization.Local.Twisted Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

attribute [local instance] twistedPointTotallyDisconnected
set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- The source height is constant over some neighbourhood of the parameter. -/
def GermHeightNeighbourhood {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {M : SourceSpace F} (D : GermCentre M)
    (a : HeightImage M.α) : Prop :=
  ∀ᶠ t in 𝓝 D.c, ∀ y, D.param.P.value y = t → (twistedHeight M.α).height y = a

/-- The height multiplier identity on compact tests, with the height taken
in the target of the Levi embedding. -/
def CompactHeightAction {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X M : SourceSpace F} (L : SourceLevi X M)
    (T : sourceGeom M →ₗ[ℂ] Dist (sourceChart X).almost) : Prop :=
  ∀ (b : HeightImage X.α → ℂ) c x R, Carried (M := M) x R →
    (∀ p ∈ closure R, b ((twistedHeight X.α).height (L.L.chart.j p)) = c) →
    ∀ f, T x ((sourceChart X).ofCompact (X.tests.classOf ((twistedHeight X.α).compactCut b f))) =
      c * T x ((sourceChart X).ofCompact (X.tests.classOf f))

/-- Near the centre, a row with finite height dependence and the compact
multiplier identity factors through the projected height component. -/
def GermHeightControlStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X M : SourceSpace F) (L : SourceLevi X M)
    (D : GermCentre M) (a : HeightImage M.α), GermHeightNeighbourhood D a →
    ∀ T : sourceGeom M →ₗ[ℂ] Dist (sourceChart X).almost,
      (∀ x, FiniteComponents (sourceChart X) (T x)) → CompactHeightAction L T →
      ∀ᶠ x in nearClasses M.tests D.index {D.c}, ∀ hx : x ∈ sourceGeom M,
        let O := sourceChart X
        T ⟨x, hx⟩ = ((T ⟨x, hx⟩).comp O.ofCompact).comp (O.component (leviHeight L.L a))

end Langlands.Stabilization.Ordinary.Local
