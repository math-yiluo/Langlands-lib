import Langlands.Endoscopy.SimultaneousTransfer.SingleTransfer
import Langlands.Endoscopy.SimultaneousTransfer.RegularBlock
import Langlands.Endoscopy.SimultaneousTransfer.LocalGrading
import Langlands.Endoscopy.SimultaneousTransfer.TargetGrading
import Langlands.Endoscopy.SimultaneousTransfer.LeviInvariants
import Langlands.Endoscopy.SimultaneousTransfer.LocalImage

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalFamily

universe u w z
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] (Z : LocalFamily.{u,w} F) (R : RowLaws.{u})

/-- The same regular inversion and germ problems for the ambient space and
    for each proper representative. -/
structure EllipticData where
  T : Type z
  [topology : TopologicalSpace T]
  [locallyCompact : LocallyCompactSpace T]
  [zeroDim : ZeroDimensionalSpace T]
  chart : Z.ClassChart T
  forward : ∀ e, (chart.parameters e).Germs
  reverse : chart.Germs R.toDescentLaws
  blocks : Z.Blocks

attribute [instance] EllipticData.topology EllipticData.locallyCompact EllipticData.zeroDim

namespace EllipticData
variable {Z R} (E : Z.EllipticData R)

include E in
theorem top : Z.TopExists := by
  exact E.chart.topExists E.forward

def parameter : OrbitParameter Z.X.α E.T := ⟨E.chart.source, E.chart.continuous, E.chart.invariant⟩

theorem comparison (coh : Z.X.D.Coherent) :
    (Z.diagram R.toDescentLaws).LocalComparison (Z.rows R.toDescentLaws)
      (E.chart.label R.toDescentLaws) := by
  exact E.chart.comparison R.toDescentLaws coh R.conjugacy E.reverse

end EllipticData

/-- A Levi family over the same field, with the Weyl action relating its full
    list of data to the pair representatives in the ambient diagram. -/
structure ProperData (A : Z.Grading) (low : Z.LowerExists) (p : Z.Proper) where
  M : LocalFamily.{u,w} F
  coherent : M.X.D.Coherent
  elliptic : M.EllipticData.{u,w,z} R
  action : (Z.layers R.toDescentLaws A low).LeviAction p (M.diagram R.toDescentLaws)
    (M.transfer R.toDescentLaws elliptic.top)

variable {Z R}

def ProperData.toLeviData {A : Z.Grading} {low : Z.LowerExists} {p : Z.Proper}
    (P : Z.ProperData.{u,w,z} R A low p) :
    (Z.layers R.toDescentLaws A low).LeviData.{u,u,w,z} p where
  M := P.M.diagram R.toDescentLaws
  m := P.M.rows R.toDescentLaws
  T := P.M.transfer R.toDescentLaws P.elliptic.top
  transfer := P.M.transfers R.toDescentLaws P.elliptic.top
  action := P.action
  determines := P.M.determination R.toDescentLaws
  inverse := P.M.inversion_of_blocks R.toDescentLaws P.coherent R.conjugacy P.elliptic.blocks
  Ω := P.elliptic.chart.locus
  topology := inferInstance
  label := P.elliptic.chart.label R.toDescentLaws
  localComparison := P.elliptic.comparison P.coherent

/-- Reduction of the simultaneous assertion to local matching in both directions,
    finite regular inversion data, geometric grading conditions and Weyl actions. -/
theorem nonarchimedean_of_germs
    (pieces : ProperPiecesStatement.{u,u,w,z}) (assembly : LocalNonarchimedeanStatement.{u,w,z})
    (compat : Z.Compatible) (A : Z.Grading) (E : Z.EllipticData.{u,w,z} R)
    (source : A.SourceGeometry) (lift : A.SourceGerms E.parameter)
    (target : A.TargetGeometry R.toDescentLaws)
    (lower : ∀ p i (hp : Z.label i = some p),
      Nonempty (LocalMatching.LocalSolutions.{u,z} (Z.lower p i hp)))
    (proper : ∀ p ∈ A.reps, Nonempty (Z.ProperData.{u,w,z} R A (lowerExists lower) p)) :
    NonarchimedeanStatement (Z.diagram R.toDescentLaws) (Z.rows R.toDescentLaws) := by
  have low := lowerExists lower
  obtain ⟨detect, image⟩ := pieces _ (Z.layers R.toDescentLaws A low)
    (fun p hp => (proper p hp).map ProperData.toLeviData)
  exact assembly R Z compat A low E.top (A.sourceGrading E.parameter R source lift low)
    (A.targetLeading R.toDescentLaws low target) detect image
    (Z.inversion_of_blocks R.toDescentLaws source.coherent R.conjugacy E.blocks)
    (E.chart.label R.toDescentLaws) (E.comparison source.coherent)

end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily
