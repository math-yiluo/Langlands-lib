import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic
import Langlands.TraceFormula.TwistedDiscrete.Selection

/-! # Differentiation on the Hilbert space of induced forms -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Manifold ContDiff
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Archimedean

namespace Langlands.Stabilization.Spectral

/-- A square-integrable inducing form represents a smooth vector for the
archimedean action. Its enveloping derivatives are represented on every
right translate by the corresponding derivatives of the infinite slices. -/
def InducedFormSmoothStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {D : InductionData F G} {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] (X : InducingParabolic D M)
    {ρ : Representation ℂ (AdelicGroupPoints F G) X.Space} (hρ : X.IsRightAction ρ)
    {φ : AdelicGroupPoints F G → ℂ} {x : X.Space} (hφ : X.IsForm φ) (_ : X.Represents x φ),
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G D.hsmooth
    letI := smoothLieGroup F G D.hsmooth
    letI : LieGroup 𝓘(ℝ, smoothModel F D.d) (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints F G) :=
      LieGroup.of_le (n := ∞) (by simp)
    let I := 𝓘(ℝ, smoothModel F D.d)
    let σ := archimedeanAction ρ hρ.norm (ofInfinite F G).toMonoidHom
    let f := fun b => (⟨functionInfiniteSlice F G φ b, hφ.1.2.1.2.1 b⟩ :
      InfinitePlotSmoothFunctions F G)
    ∃ w : Langlands.Archimedean.smoothVectors I σ, w.val = x ∧
      ∀ (Z : AdelicEnvelopingAlgebra F G D.hsmooth) (y : AdelicGroupPoints F G),
        let ψ := fun g => (plotSmoothEnvelopingAction F G D.hsmooth D.hcalc Z
          (f (finite F G g))).val (infinite F G g)
        X.Represents (ρ y (SmoothVectorManifold.envelopingAction I σ Z w).val)
          (fun g => ψ (g * y))

end Langlands.Stabilization.Spectral
