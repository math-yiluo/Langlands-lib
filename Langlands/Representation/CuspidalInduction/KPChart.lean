import Langlands.Representation.CuspidalInduction.KPCompact

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal ValuativeRel
namespace CuspidalInduction.RootMotion.KP
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Filter Topology
attribute [local instance] affineSource pointTopology
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {P : ParahoricBuildingData G}
open ValuationBuildingData AffineRootSystem
attribute [local instance] metricRootFintype RootTranslationMetric.normedAddCommGroup
  RootTranslationMetric.normedSpace RootTranslationMetric.innerProductSpace
  apartmentMetricSpace apartmentNormedAddTorsor RootTranslationMetric.finiteDimensional

variable [MetricSpace P.ReducedBuilding] (B : Filtration P) (A : RootData B.Z)
    (tr : Connected.Transport P) (iso : ∀ g, Isometry (P.translatedApartmentMap g))

def Filtration.depthGeometry : DepthGeometry (rationalPoints G) P.ReducedBuilding := by
  let C := (compact_set P).choose
  have cp := (compact_set P).choose_spec
  exact {
    K := B.K
    J := B.J
    compact := B.compact
    isOpen := B.isOpen
    fixes := B.fixes tr
    conj := B.conjugate
    weak := B.anti
    strict := B.mem
    left := B.left
    basis := B.basis
    nearby := B.nearby tr iso A
    across := B.across tr iso A
    alcove := P.apartmentMap '' C
    closed := cp.1.image (apartment_iso iso).continuous
    meets := cp.2
    finite := B.finite A.apartment cp.1 }

section
variable {D : KPBuildingDatum G} (h : D.SatisfiesGroupAxioms)
    (pr : PrasadRationalStatement.{u}) (M : MetricSpace D.base.ReducedBuilding)
    (npc : letI := M; Langlands.Geometry.Metric.KP.IsNonpositivelyCurved D.base.ReducedBuilding)
    (maps : letI := M; ∀ g, Isometry (D.base.translatedApartmentMap g))
    (L : Filtration D.base)
    (fil : L.Z.SatisfiesFiltrationAxioms) (double : L.Z.IsDoubleRootCommutatorFriendly)
    (op : L.Z.IsOpenFiltration) (basis : MoyPrasadDeeperNormalBasisStatement.{u})

def chartData : Actual.ChartData D.base := by
  let _ := M
  have root := actual_data h fil double op basis
  have move := transport h pr (apartment_iso maps).injective
  exact {
    Z := L.Z
    data := root
    blocks := actual_blocks h
    tr := move
    metric := M
    npc := npc
    iso := maps
    level := L.depthGeometry root move maps
    law := L.law
    move := L.move
    bounded := bounded h }

theorem strict_eq : Actual.strict (chartData h pr M npc maps L fil double op basis) = L.K := rfl

theorem weak_eq : Actual.weak (chartData h pr M npc maps L fil double op basis) = L.J := rfl

end

end CuspidalInduction.RootMotion.KP
