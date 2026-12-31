import Langlands.Representation.CuspidalInduction.ChartData
import Langlands.Geometry.Building.GroupAxiomsExistenceStatement
import Langlands.Geometry.Building.GenericSpecialFixedPoint
import Langlands.Geometry.Building.ApartmentRootRays
import Langlands.Geometry.Building.PointParahoricRootIntersection
import Langlands.Geometry.Building.MoyPrasadGlobalExchange
import Langlands.Geometry.Building.MoyPrasadPositiveCollection
import Langlands.GroupScheme.Rational.RootRankOneFactorizationProof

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
    {D : KPBuildingDatum G} (h : D.SatisfiesGroupAxioms)

include h

theorem actual_radical {v : TranslationSpace D.base.i} {m : cocharacterLattice D.base.S}
    (s : Signs (P := D.base) v m) :
    positive D.base.i v =
      (Dynamic.unipotent (CommGroupScheme.groupHom m ≫ D.base.i)).carrier (Over.mk (𝟙 _)) := by
  apply le_antisymm (radical_le (P := D.base) (v := v) fun a => (s a).1.mpr)
  apply RelativeRoot.dynamicUnipotent_le_of_positive_rootGroups
    D.base.isConnectedReductive D.base.isMaximalSplitTorus m
  · intro a ha b hb ne
    exact D.base.apartment.disjoint_cyclicTail_indivisibleRoots D.base.centralizer
      h.affineRootSystem.apartmentAxioms D.base.isMaximalSplitTorus.isSplitSubtorus.1 ha.1 hb.1 ne
  intro a ha
  exact generator D.base.i (0 < ·) v ⟨a,ha.1.1⟩ ((s _).1.mp ha.2)

theorem actual_blocks : BlocksOrdered D.base := by
  intro x r m n a ha
  have base := h.affineRootSystem.apartmentAxioms
  exact D.base.apartment.range_orderedPositiveFiltrationBlockProduct_eq_iSup
    base.isAffineRootSystem_extendedAffineRoots base.derivativeRoots_extendedAffineRoots
    x r r.coe_nonneg m a ha

theorem actual_data {Z : D.base.CentralizerFiltration} (fil : Z.SatisfiesFiltrationAxioms)
    (double : Z.IsDoubleRootCommutatorFriendly) (op : Z.IsOpenFiltration)
    (basis : MoyPrasadDeeperNormalBasisStatement.{u}) : RootData Z := by
  have apt := h.affineRootSystem.apartmentAxioms
  refine ⟨apt,fil,double,op,basis,?_,fun s => actual_radical h s,?_⟩
  · intro x r hr m hm
    exact Z.moyPrasad_eq_negative_image_positive apt fil.1 x r hr m hm
  intro x m hm g hg
  exact D.base.mem_positiveRootGroups_of_mem_unipotent_of_mem_parahoric apt
    (rootRankOneFactorization F G D.base.isConnectedReductive D.base.S D.base.i
      D.base.isMaximalSplitTorus) x m hm hg.1 hg.2

end CuspidalInduction.RootMotion.KP
