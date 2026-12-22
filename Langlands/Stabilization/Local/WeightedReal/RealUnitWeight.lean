import Langlands.Stabilization.Local.WeightedReal.Equisingular
import Langlands.Endoscopy.GeometricTransfer.ArchIntegrals

/-! # The equisingular real weighted integral for the full Levi -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Analysis Langlands.GMFamily
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff SimultaneousTransfer.PointInstances
  Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

variable {G : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (D : SourceData θ)
  (N : ArchIntegrals.Neutral D) (p : Regular θ)

/-- The full Levi uses the same origin in both charts. -/
def fullLeviChart : LeviChart θ θ where
  reductive := D.reductive
  outer := D.finiteOrder
  leviOuter := D.finiteOrder
  j := 𝟙 G
  z := 1
  twist := by simp [adjointAt, innerIso_one_hom]

/-- The full centralizer model used for the neutral orbital measure. -/
def regularCentralizer : RealCentralizer θ p.val where
  Z := (N.model p).Z
  i := (N.model p).i
  represents := (N.model p).represents

theorem fullLeviStabilizer :
    (fullLeviChart D).stabilizer (regularCentralizer D N p) = neutralPoints (N.model p).i := by
  have he : rationalPoints.map (𝟙 G) = MonoidHom.id (rationalPoints G) := by
    ext x
    simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id, MonoidHom.id_apply]
  change (neutralPoints (N.model p).i).map (rationalPoints.map (𝟙 G)) = _
  rw [he, Subgroup.map_id]

/-- Transport the neutral quotient measure along the subgroup identity. -/
def fullLeviMeasure : OrbitMeasure D.dg ((fullLeviChart D).stabilizer (regularCentralizer D N p)) :=
  (fullLeviStabilizer D N p).symm ▸ N.measure p

/-- MW II.1.2 and V.1.3 at the full Levi, on the strongly regular locus.
The relative Haar mass is retained explicitly. -/
def RealUnitWeightStatement : Prop :=
  ∀ (G : GroupScheme (Spec (CommRingCat.of ℝ))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom] (θ : G ≅ G)
    (D : SourceData θ) (N : ArchIntegrals.Neutral D) (p : Regular θ),
    realDiscriminantRoot θ p.val = targetRoot p ∧
    ∃ h : Equisingular (fullLeviChart D) (regularCentralizer D N p),
      ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V (rationalPoints G)]
        (k : ArchIntegrals.SourceConverges D V)
        (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] (R : Finset E)
        (A : RealParabolicHeights (fullLeviChart D) R (centralSpace R))
        (dV : Measure (relativeSpace R (centralSpace R))) [dV.IsAddHaarMeasure]
        (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)),
        equisingularJ A dV (regularCentralizer D N p) h (fullLeviMeasure D N p) D.ω f =
          (dV.real Set.univ : ℂ) * ArchIntegrals.source D N V k p f

end Langlands.Stabilization.Local.WeightedReal
