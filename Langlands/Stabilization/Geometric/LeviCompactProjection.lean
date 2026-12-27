import Langlands.Stabilization.Geometric.UnipotentOriginalPlaces
import Langlands.Global.AdelicIwasawaHeight
import Langlands.Global.AdelicGroupHaarMeasure

/-! # Projecting the compact measure in an adelic Iwasawa decomposition -/

noncomputable section

open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.Ordinary.RationalTest MeasureTheory
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

attribute [local instance] Component.pointTopology component_affine component_finiteType
  component_group component_hausdorff component_locallyCompact OrbitalLift.place_locallyCompact

/-- The finite product projection from an adelic compact, including the transport
of normalized Haar measure to the product of the local Haar probabilities. -/
def GlobalLeviEmbedding.RationalParabolic.LocalIwasawa.ProjectsFrom
    {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {m : GlobalLeviEmbedding M G} {i : M.Index} {R : m.RationalParabolic i}
    {V : Finset (Place F)} (D : R.LocalIwasawa V)
    (K : Subgroup (AdelicGroupPoints F (G.component (m.index i)).G)) : Prop :=
  ∃ π : K →* ∀ t : V, D.K t, Continuous π ∧ Function.Surjective π ∧
    (∀ k t, (π k t).val = atPlace F _ t.val k.val) ∧
    ∀ dk : Measure K, dk.IsHaarMeasure → IsProbabilityMeasure dk →
      dk.map π = Measure.pi D.probability

/-- Every adelic maximal Iwasawa compact gives the local compact data. The
full integration data with such compacts exist for each Levi induction. -/
def LeviCompactProjectionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F],
    (∀ {M G : GlobalKGroup F} {m : GlobalLeviEmbedding M G} {i : M.Index}
      (R : m.RationalParabolic i) (K : Subgroup (AdelicGroupPoints F (G.component (m.index i)).G)),
      IsParabolicIwasawaCompact F _ R.P R.p K →
        ∀ V : Finset (Place F), ∃ D : R.LocalIwasawa V, D.ProjectsFrom K) ∧
    ∀ {A : CoefficientCase.{u,v,w,r} F} (I : LeviInduction A),
      ∃ E : I.PlaceIntegral, ∀ i, ∃ K,
        IsParabolicIwasawaCompact F _ (E.R i).P (E.R i).p K ∧ (E.K i).ProjectsFrom K

end Langlands.Stabilization.Geometric
