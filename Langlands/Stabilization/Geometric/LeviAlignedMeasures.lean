import Langlands.Stabilization.Geometric.LeviOrbitCoverage
import Langlands.Stabilization.Geometric.LeviRegularComparison
import Langlands.Stabilization.Geometric.LeviShiftedMeasures

/-! # Alignment of regular orbital measures with Levi images -/

noncomputable section
open Langlands.Global
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

universe u v w r
namespace Langlands.Stabilization.Geometric
open GeometricTests LeviInduction LeviInduction.Integration OrbitalLift
attribute [local instance] partTopology GlobalCentralTorus.domain_group
  GlobalCentralTorus.domain_hausdorff GlobalCentralTorus.domain_secondCountable
  GlobalCentralTorus.domain_locallyCompact

/-- A pair of quotient measures over a source lift and its actual image.
Their orbital ratios are specified relative to the two basis vectors. -/
def LeviInduction.PairedRatios {F : Type u} [Field F] [NumberField F]
    {A : CoefficientCase.{u,v,w,r} F} (I : LeviInduction A)
    (b : I.M.ζ.OrbitalClass I.M.V) (d : A.ζ.OrbitalClass A.V) (i : I.M.G.Index)
    (x : I.sourceAt i) (m : QuotientMeasure x) (n : QuotientMeasure (inclusion i x).val)
    (α β : ℂˣ) : Prop :=
  I.M.D.OrbitalRatio b m α ∧ A.D.OrbitalRatio d n β

/-- The target measures may be moved to the images of the chosen regular
source lifts with one central translation for the whole stable class. -/
def LeviAlignedMeasuresStatement : Prop :=
  LeviStableImageStatement.{u} → LeviRegularConjugacyStatement.{u} →
  LeviOrbitSeparationStatement.{u} → LeviCosetDescentStatement.{u} →
  LeviGaloisCosetStatement.{u} → FrameInnerChangeStatement.{u} →
  LeviIndexCoverageStatement.{u} → LeviFrameCoverageStatement.{u} →
  LeviOrbitFactorsStatement.{u} → LeviOrbitCoverageStatement.{u} →
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {I : LeviInduction A} (M : I.M.D.RegularNormalization) (N : A.D.RegularNormalization)
    (δ : I.M.ζ.RegularStableClass I.M.V) (ε : A.ζ.RegularStableClass A.V),
    I.MeetsAmbient δ ε → I.EqualOrbitCounts δ ε ∧
      ∃ (φ : ↥δ.orbits ≃ ↥ε.orbits) (z : A.Z.Points A.V) (α β : ℂˣ),
        ∀ b : ↥δ.orbits, ∃ (i : I.M.G.Index) (x : I.sourceAt i)
            (m : QuotientMeasure x) (n : QuotientMeasure (inclusion i x).val),
          (⟨I.M.G.indices I.M.V i,x.val⟩ : I.M.G.Points I.M.V) =
            ⟨(M.lifts δ).component b,((M.lifts δ).point b).val⟩ ∧
          MovedBy ((M.lifts δ).measure b) m 1 ∧ MovedBy ((N.lifts ε).measure (φ b)) n z ∧
          I.PairedRatios b.val (φ b).val i x m n α β

end Langlands.Stabilization.Geometric
