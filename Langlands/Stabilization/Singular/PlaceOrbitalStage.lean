import Langlands.Stabilization.Singular.SliceProduct
import Langlands.Stabilization.Singular.PlaceOrbitalValue

/-! # Local orbital distributions on compact supports -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Function
open Langlands.Global Langlands.TraceFormula Langlands.BaseChange
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Singular
open Elliptic

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- In a geometric class with an adelic point the matching local orbits are
closed with proper orbit parametrizations. All weighted sums of local orbital
values are continuous linear functionals for fixed compact support. -/
def PlaceOrbitalStageStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (r : SemisimpleDatum F G)
    (x : AdelicGroupPoints F G), r.InClass x → ∀ (v : Place F),
    (∀ y : placeLocus r v,
      Topology.IsClosedEmbedding (twistedOrbitFunction (MonoidHom.id _) y.val id)) ∧
    ∀ (dg : Measure (PlaceGroupPoints F G v)) [dg.IsHaarMeasure]
      (m : RegularOrbitalMeasures (MonoidHom.id _) dg (placeLocus r v))
      (w : ConjClasses (PlaceGroupPoints F G v) → ℂ),
      IsStageFunctional (fun f => ∑ᶠ c, w c * placeOrbitalValue r v m f c)

end Langlands.Stabilization.Singular
