import Langlands.Endoscopy.SimultaneousTransfer.ForwardDescent
import Langlands.Endoscopy.SimultaneousTransfer.OrbitalDescent
import Langlands.Endoscopy.SimultaneousTransfer.SourceSections
import Langlands.Endoscopy.SimultaneousTransfer.CharacterRows
import Langlands.Endoscopy.SimultaneousTransfer.ProperPieces
import Langlands.Endoscopy.SimultaneousTransfer.ComparisonFromRows
import Langlands.Endoscopy.SimultaneousTransfer.NonarchimedeanReduction
import Langlands.Endoscopy.SimultaneousTransfer.SimultaneousEquiv
import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleOrbitProper
import Langlands.Endoscopy.SimultaneousTransfer.OrbitalInterpolation
import Langlands.Endoscopy.SimultaneousTransfer.StableClassRestriction
import Langlands.Endoscopy.SimultaneousTransfer.StableSeparation
import Langlands.Endoscopy.SimultaneousTransfer.TransitionDensity
import Langlands.Endoscopy.SimultaneousTransfer.LeviClassDescent
import Langlands.Endoscopy.SimultaneousTransfer.LeviCentralizer
import Langlands.Endoscopy.SimultaneousTransfer.TowerOverlap
import Langlands.Endoscopy.SimultaneousTransfer.StableLocal

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer

universe u w z

/-- Supply the geometric and measure comparisons and stable local constancy.
The remaining inputs are three density results. -/
theorem RowLaws.of_density
    (strong : StrongDensityStatement.{u}) (common : CommonDensityStatement.{u})
    (ambient : AmbientDensityStatement.{u}) : RowLaws.{u} :=
  .of_descent (.of_classes stableClassRestriction stableSeparation transitionDensity stableLocal strong)
    leviClassDescent leviCentralizer common ambient

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

/-- Parameter space for one proper occurrence, allowing both kinds of forward charts. -/
structure LocalMatching.ForwardCharts {X : SourceSpace F} {Y : StableSpace F}
    (B : LocalMatching X Y) where
  T : Type z
  [topology : TopologicalSpace T]
  [zeroDim : ZeroDimensionalSpace T]
  chart : B.Parameters T
  cover : chart.Covered.{u,w,z}

attribute [instance] LocalMatching.ForwardCharts.topology LocalMatching.ForwardCharts.zeroDim

namespace LocalFamily
variable (Z : LocalFamily.{u,w} F) (R : RowLaws.{u})

/-- Local data required on the ambient family and separately on each
representative Levi. The transfer in the reverse comparison is constructed
from the forward charts. -/
structure EllipticCharts where
  T : Type z
  [topology : TopologicalSpace T]
  [hausdorff : T2Space T]
  [compact : LocallyCompactSpace T]
  [zeroDim : ZeroDimensionalSpace T]
  chart : Z.ClassChart T
  compat : Z.Compatible
  characters : ∀ p ∈ Z.essential, ∃ B : Z.CharacterRows.{u,w,w}, p.val ∈ Z.fiber (B.row 0)
  cover : ∀ e, (chart.parameters e).Covered.{u,w,z}
  reverse : ∀ a : chart.locus, ∃ P : RegularRegion chart R.toDescentLaws,
    ∃ L : OrbitalDescent (R := R) P (chart.topExists fun e =>
      (chart.parameters e).germs_of_covered (cover e) R.locallyConstant), Nonempty (L.Rows a)

attribute [instance] EllipticCharts.topology EllipticCharts.hausdorff EllipticCharts.compact
  EllipticCharts.zeroDim

variable {Z R}
namespace EllipticCharts
variable (C : Z.EllipticCharts.{u,w,z} R)

include C in
theorem top : Z.TopExists :=
  C.chart.topExists fun e => (C.chart.parameters e).germs_of_covered (C.cover e) R.locallyConstant

def parameter : OrbitParameter Z.X.α C.T :=
  ⟨C.chart.source, C.chart.continuous, C.chart.invariant⟩

def toData : Z.EllipticData.{u,w,z} R :=
  C.chart.ofOrbitalDescent R ⟨matchingSum, semisimpleOrbitProper, orbitalInterpolation⟩ C.compat
    (Z.blocks_of_characterRows C.characters)
    (fun e => (C.chart.parameters e).germs_of_covered (C.cover e) R.locallyConstant) C.reverse

end EllipticCharts

/-- An independent elliptic calculation on a Levi, with the action relating
its own elliptic coordinates to those in the ambient family. -/
structure LeviCharts (R : RowLaws.{u}) (A : Z.Grading) (low : Z.LowerExists) (p : Z.Proper) where
  M : LocalFamily.{u,w} F
  coherent : M.X.D.Coherent
  charts : M.EllipticCharts.{u,w,z} R
  action : (Z.layers R.toDescentLaws A low).LeviAction p (M.diagram R.toDescentLaws)
    (M.transfer R.toDescentLaws charts.top)

def LeviCharts.toData {A : Z.Grading} {low : Z.LowerExists} {p : Z.Proper}
    (P : LeviCharts.{u,w,z} R A low p) :
    Z.ProperData.{u,w,z} R A low p := ⟨P.M, P.coherent, P.charts.toData, P.action⟩

theorem LeviTowers.covariant (A : Z.LeviTowers) (p : Z.Proper) (coh : Z.X.D.Coherent)
    (d : DescentLaws.{u}) (sep : A.Separated p) :
    ((A.withWeyl coh).grading d).Covariant p :=
  fun a => A.prescribed_conj p coh d a sep

variable (Z R)

def LowerCharts : Prop := ∀ p i (h : Z.label i = some p),
  Nonempty (LocalMatching.ForwardCharts.{u,w,z} (Z.lower p i h))

theorem LowerCharts.existsMatches {Z : LocalFamily.{u,w} F} (h : Z.LowerCharts.{u,w,z}) (loc : StableLocalStatement.{u}) :
    Z.LowerExists := fun p i hp => (h p i hp).elim fun B =>
  (B.chart.solutions B.cover loc).existsMatches

/-- The analytic and geometric conditions on a family with all its Levi data. -/
structure ChartCriterion where
  ambient : Z.EllipticCharts.{u,w,z} R
  grading : Z.Grading
  source : grading.SourceGeometry
  extension : grading.SourcePatches ambient.parameter
  target : grading.TargetGeometry R.toDescentLaws
  lower : Z.LowerCharts.{u,w,z}
  proper : ∀ p ∈ grading.reps, Nonempty (LeviCharts.{u,w,z} R grading
    (lower.existsMatches R.locallyConstant) p)

namespace ChartCriterion

/-- Use the joint kernels of nested restrictions for the cuspidal spaces. -/
def of_towers {Z : LocalFamily.{u,w} F} {R : RowLaws.{u}}
    (A : Z.LeviTowers) (src : A.SourceIncidence) (tgt : A.TargetIncidence R.toDescentLaws)
    (ambient : Z.EllipticCharts.{u,w,z} R)
    (extension : (A.grading R.toDescentLaws).SourcePatches ambient.parameter)
    (lower : Z.LowerCharts.{u,w,z})
    (proper : ∀ p ∈ A.reps, Nonempty (LeviCharts.{u,w,z} R (A.grading R.toDescentLaws)
      (lower.existsMatches R.locallyConstant) p)) :
    Z.ChartCriterion.{u,w,z} R where
  ambient := ambient
  grading := A.grading R.toDescentLaws
  source := A.sourceGeometry _ src
  extension := extension
  target := A.targetGeometry _ tgt
  lower := lower
  proper := proper

variable {Z R} (C : Z.ChartCriterion.{u,w,z} R)
  (rows : LocalRowComparisonStatement.{u,w})

abbrev layers := Z.layers R.toDescentLaws C.grading (C.lower.existsMatches R.locallyConstant)

abbrev transfer := Z.transfer R.toDescentLaws C.ambient.top

include rows in
theorem comparison (T) (h : (Z.diagram R.toDescentLaws).Transfers (Z.rows R.toDescentLaws) T) :
    ∃ U, C.layers.Comparison T U := by
  obtain ⟨U, hc, _⟩ := comparisonFromRows _ C.layers _ (Z.covers R.toDescentLaws)
    (rows R Z C.ambient.compat C.grading (C.lower.existsMatches R.locallyConstant)) T h
  exact ⟨U, hc⟩

theorem pieces : C.layers.ProperDetection ∧ C.layers.ProperLifting :=
  properPieces.{u,u,w,z} _ C.layers
    fun p hp => (C.proper p hp).map fun B => B.toData.toLeviData

theorem sourceGrading : C.layers.SourceGrading :=
  C.grading.sourceGrading C.ambient.parameter R C.source
    (C.grading.germs_of_patches C.ambient.parameter R C.source.coherent C.extension) _

include C rows in
theorem nonarchimedean :
    NonarchimedeanStatement (Z.diagram R.toDescentLaws) (Z.rows R.toDescentLaws) := by
  let E := C.ambient.toData
  exact nonarchimedeanReduction _ _ C.layers (Z.covers _) C.ambient.top (Z.determination _)
    (C.comparison rows) C.sourceGrading (C.grading.targetLeading _ _ C.target)
    C.pieces.1 C.pieces.2
    (Z.inversion_of_blocks _ C.source.coherent R.conjugacy E.blocks)
    (E.chart.label R.toDescentLaws) (E.comparison C.source.coherent)

include C rows in
theorem image : (Z.diagram R.toDescentLaws).Image C.transfer := by
  obtain ⟨T, _, ht, him⟩ := C.nonarchimedean rows
  rw [ht C.transfer (Z.transfers R.toDescentLaws C.ambient.top)]
  exact him

/-- The equivalence to all compatible extended coordinates from the charts. -/
def equiv : (Z.diagram R.toDescentLaws).source.Q ≃ₗ[ℂ] (Z.diagram R.toDescentLaws).simultaneous :=
  (C.comparison rows C.transfer (Z.transfers _ C.ambient.top)).choose_spec.equiv
    (Z.covers _) (C.image rows)

theorem project (x : (Z.diagram R.toDescentLaws).source.Q) :
    (Z.diagram R.toDescentLaws).projection (C.equiv rows x) = C.transfer x :=
  (C.comparison rows C.transfer (Z.transfers _ C.ambient.top)).choose_spec.top x

/-- Every proper component of a simultaneous family is the lower transfer
of the corresponding constant term of its reconstructed source. -/
theorem inverse_levi (y : (Z.diagram R.toDescentLaws).simultaneous)
    (p : Z.Proper) (i : Z.Plus) (h : Z.label i = some p) :
    (Z.lower p i h).transfer R.toDescentLaws (C.lower.existsMatches R.locallyConstant p i h)
      ((Z.sourceLevi p).constant R.toDescentLaws ((C.equiv rows).symm y)) = y.val i :=
  (C.comparison rows C.transfer (Z.transfers _ C.ambient.top)).choose_spec.inverse_levi
    (Z.covers _) (C.image rows) y p i h

theorem inverse_cuspidal (y : (Z.diagram R.toDescentLaws).simultaneous) :
    (C.equiv rows).symm y ∈ (Z.diagram R.toDescentLaws).cuspidal ↔ C.layers.targetBelow 0 y.val :=
  (C.comparison rows C.transfer (Z.transfers _ C.ambient.top)).choose_spec.inverse_cuspidal
    (Z.covers _) (C.image rows) C.sourceGrading C.pieces.1 y

end ChartCriterion
end LocalFamily
end Langlands.Endoscopy.SimultaneousTransfer
