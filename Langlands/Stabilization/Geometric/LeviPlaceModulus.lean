import Langlands.Stabilization.Geometric.LeviRadicalScales

/-! # The radical modulus at each place of a Levi element -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.Global Langlands.GroupScheme Langlands.HaarModulus
open Langlands.TraceFormula.Ordinary.RationalTest
open scoped Classical CategoryTheory.MonObj NNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

universe u v w r
namespace Langlands.Stabilization.Geometric
open GeometricTests OrbitalLift
attribute [local instance] Component.pointTopology component_affine component_finiteType
  component_group component_hausdorff component_locallyCompact component_secondCountable
  place_locallyCompact place_secondCountable partTopology
  GlobalCentralTorus.domain_group GlobalCentralTorus.domain_hausdorff
  GlobalCentralTorus.domain_secondCountable GlobalCentralTorus.domain_locallyCompact
  LeviInduction.domainMeasurable LeviInduction.domainBorel
  GlobalLeviEmbedding.RationalParabolic.affine_radical
  GlobalLeviEmbedding.RationalParabolic.finiteType_radical

/-- Inclusion of radical points over the completion into the indicated
local component via the localization of the ambient group. -/
def GlobalLeviEmbedding.RationalParabolic.placeRadical
    {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {m : GlobalLeviEmbedding M G} {i : M.Index} (R : m.RationalParabolic i) (s : Place F) :
    PlaceGroupPoints F R.U s →*
      ((G.localGroup s).component ((G.localization s).index (m.index i))).points :=
  ((G.localization s).component (m.index i)).fromPlacePoints.comp
    (R.U.affinePointsTarget (R.j ≫ R.p) (placeCompletion F s))

/-- Conjugation on the global radical gives unique local automorphisms.
Both the modulus and its positive square root are products of the
corresponding local factors. -/
def LeviPlaceModulusStatement : Prop :=
  LeviRadicalScalesStatement.{u,v,w,r} →
  ∀ (h : UnipotentRadicalCellsStatement.{u})
    {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {m : GlobalLeviEmbedding M G} {i : M.Index} (R : m.RationalParabolic i)
    (Z : GlobalCentralTorus G) (V : Finset (Place F))
    (hv : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V)
    (y : m.ambientLevi Z V i),
      letI := (R.closed_radicalGroup Z V).locallyCompactSpace
      let Δ := (restrictCharacter (R.radicalGroup Z V) _
        (R.decomposition Z V h hv).levi_le_normalizer y : ℝ≥0)
      ∃! a : ∀ s : V, PlaceGroupPoints F R.U s.val ≃ₜ* PlaceGroupPoints F R.U s.val,
        (∀ s u, R.placeRadical s.val (a s u) =
          MulAut.conj (y.val.val s) (R.placeRadical s.val u)) ∧
        Δ = ∏ s, mulEquivHaarChar (a s) ∧
        NNReal.sqrt Δ = ∏ s, NNReal.sqrt (mulEquivHaarChar (a s))

end Langlands.Stabilization.Geometric
