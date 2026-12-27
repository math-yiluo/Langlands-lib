import Langlands.TraceFormula.TwistedDiscrete.CanonicalProfileFiniteness
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic

/-! # Finiteness at a fixed infinitesimal character in discrete induction -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Manifold ContDiff
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.SelectedTrace

namespace Langlands.Stabilization.Spectral

/-- Smooth eigenvectors of the enveloping center with fixed level and compact
profiles span a finite-dimensional space in the induced Hilbert completion. -/
def InducedProfileStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {D : InductionData F G} {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] (X : InducingParabolic D M)
    {ρ : Representation ℂ (AdelicGroupPoints F G) X.Space} (hρ : X.IsRightAction ρ)
    (ν : CanonicalInfinitesimalCharacter F G D.hsmooth)
    (J : OpenSubgroup (FiniteAdelicGroupPoints F G))
    (E : Submodule ℂ (D.K.comap (ofInfinite F G).toMonoidHom → ℂ)) (_ : FiniteDimensional ℂ E),
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G D.hsmooth
    letI := smoothLieGroup F G D.hsmooth
    letI : LieGroup 𝓘(ℝ, smoothModel F D.d) (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints F G) :=
      LieGroup.of_le (n := ∞) (by simp)
    let j := (ofInfinite F G).toMonoidHom
    let σ := archimedeanAction ρ hρ.norm j
    FiniteDimensional ℂ (smoothCharacterSpace (smoothModel F D.d) σ ν ⊓
      profileAtLevel ρ hρ.norm (D.K.comap j) J E : Submodule ℂ X.Space)

end Langlands.Stabilization.Spectral
