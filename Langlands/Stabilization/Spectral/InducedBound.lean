import Langlands.TraceFormula.TwistedDiscrete.CanonicalProfileBound
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic

/-! # Compact profiles on the selected discrete inducing space -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Manifold ContDiff
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.SelectedTrace Langlands.RealReductive

namespace Langlands.Stabilization.Spectral

/-- At a fixed infinitesimal character the selected closed span in the inducing
space satisfies a polynomial dimension bound at each finite level. -/
def InducedBoundStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {D : InductionData F G} {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] (X : InducingParabolic D M)
    {ρ : Representation ℂ (AdelicGroupPoints F G) X.Space} (hρ : X.IsRightAction ρ)
    (ν : CanonicalInfinitesimalCharacter F G D.hsmooth)
    (U T : Subgroup (AdelicGroupPoints F G)) (c : AdelicGroupPoints F G → ℂ)
    {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (R : RealReductiveGroup 𝔸 (InfiniteAdelicGroupPoints F G)),
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G D.hsmooth
    letI := smoothLieGroup F G D.hsmooth
    letI : LieGroup 𝓘(ℝ, smoothModel F D.d) (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints F G) :=
      LieGroup.of_le (n := ∞) (by simp)
    let W := selectedSubspace 𝓘(ℝ, smoothModel F D.d) ρ hρ.norm (ofInfinite F G).toMonoidHom ν U T c
    HasPolynomialProfileBound ρ hρ.norm W R.maximalCompact

end Langlands.Stabilization.Spectral
