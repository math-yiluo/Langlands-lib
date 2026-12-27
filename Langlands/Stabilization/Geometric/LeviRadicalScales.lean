import Langlands.Stabilization.Geometric.UnipotentOriginalPlaces

/-! # Local Haar scales for the unipotent radical -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Langlands.TraceFormula.Ordinary.RationalTest
open MeasureTheory MeasureTheory.Measure
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

attribute [local instance] Component.pointTopology component_affine component_finiteType
  component_group component_hausdorff component_locallyCompact GeometricTests.partTopology
  OrbitalLift.place_locallyCompact GlobalCentralTorus.domain_group GlobalCentralTorus.domain_hausdorff
  GlobalCentralTorus.domain_secondCountable GlobalCentralTorus.domain_locallyCompact
  LeviInduction.domainMeasurable LeviInduction.domainBorel
  GlobalLeviEmbedding.RationalParabolic.affine_radical
  GlobalLeviEmbedding.RationalParabolic.finiteType_radical

/-- The ratio of two measures transported from products of local Haar measures
is the product of the local ratios. For any integration with the specified
product compact, fixing the scales off one place determines a unique family
of local Haar measures giving the original integration. -/
def LeviRadicalScalesStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F],
    (∀ {M G : GlobalKGroup F} {m : GlobalLeviEmbedding M G} {i : M.Index}
      (R : m.RationalParabolic i) (Z : GlobalCentralTorus G) (V : Finset (Place F))
      (hv : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V)
      (du eu : ∀ v : V, Measure (PlaceGroupPoints F R.U v.val))
      (hd : ∀ v, (du v).IsHaarMeasure) (he : ∀ v, (eu v).IsHaarMeasure),
      letI := R.radicalHaar_isHaar Z V hv du hd
      letI := R.radicalHaar_isHaar Z V hv eu he
      haarScalarFactor (R.radicalHaar Z V du hv) (R.radicalHaar Z V eu hv) =
        ∏ v, haarScalarFactor (du v) (eu v)) ∧
    ∀ {A : CoefficientCase.{u,v,w,r} F} {I : LeviInduction A} (D : I.Integration)
      (K : ∀ i, (D.R i).LocalIwasawa A.V), (∀ i, (K i).subgroup A.Z = D.K i) →
      ∀ (q : A.V) (du : ∀ i, ∀ v : A.V, Measure (PlaceGroupPoints F (D.R i).U v.val)),
      (∀ i v, (du i v).IsHaarMeasure) →
      ∃! eu : ∀ i, ∀ v : A.V, Measure (PlaceGroupPoints F (D.R i).U v.val),
        (∀ i v, v ≠ q → eu i v = du i v) ∧
        ∃ heu : ∀ i v, (eu i v).IsHaarMeasure,
          (LeviInduction.PlaceIntegral.mk D.R K eu heu).integration = D

end Langlands.Stabilization.Geometric
