import Langlands.Stabilization.Spectral.AdelicSpectralLabel
import Langlands.Stabilization.Global.HeckeTransfer

/-! # Transfer of individual spectral labels at a fixed set of places -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete Langlands.Shimura.LevelHecke
open Langlands.Stabilization.Global

namespace Langlands.Stabilization.Spectral

variable {F : Type} [Field F] [NumberField F]
  {G J : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine J.X.left]

section Infinite

variable [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType J.X.hom]

/-- The algebra on which `CanonicalInfinitesimalCharacter` is evaluated. -/
abbrev AdelicTwist.envelopingCenter (D : AdelicTwist F G) :=
  letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  letI := InfiniteAdelicGroupPoints.smoothChartedSpace F G D.smooth
  letI := InfiniteAdelicGroupPoints.smoothLieGroup F G D.smooth
  letI : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F D.dim) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra
    𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F D.dim) (InfiniteAdelicGroupPoints F G)))

/-- Central restriction data for an auxiliary group `J` of a relevant datum.
`specialize` imposes the prescribed infinitesimal character of the auxiliary
central torus. `pull` is the restriction of invariant polynomials via the
infinitesimal parameter map, in Harish-Chandra coordinates. -/
structure InfinitesimalRestriction (E : AdelicTwist F J) (D : AdelicTwist F G) where
  Q : Type
  [ring : CommRing Q]
  [scalar : Algebra ℂ Q]
  specialize : E.envelopingCenter →ₐ[ℂ] Q
  onto : Function.Surjective specialize
  pull : D.envelopingCenter →ₐ[ℂ] Q

attribute [instance] InfinitesimalRestriction.ring InfinitesimalRestriction.scalar

/-- `ν' ↦ ν` with the central restriction maps of the given datum. -/
def InfinitesimalRestriction.Related {E : AdelicTwist F J} {D : AdelicTwist F G}
    (R : InfinitesimalRestriction E D)
    (ν' : CanonicalInfinitesimalCharacter F J E.smooth)
    (ν : CanonicalInfinitesimalCharacter F G D.smooth) : Prop :=
  ∃ ψ : R.Q →ₐ[ℂ] ℂ, ν' = ψ.comp R.specialize ∧ ν = ψ.comp R.pull

end Infinite

variable {K : AdelicLevels F G} {K' : AdelicLevels F J}
  {V : Finset (FinitePlace F)} {U : HeckeSpectrum F G} {U' : HeckeSpectrum F J}
  {H : HeckeData F G} {H' : HeckeData F J}

/-- One-place eigenvalues of the actual outside Hecke character. -/
def AdelicLevels.localValue (c : K.Character V) (v : FinitePlace F)
    (x : PlaceGroupPoints F G (.inr v)) : ℂ :=
  awayHeckeValue (awayPoints F G V) (K.away V) c (atOnePlace F G v x)

/-- The Satake description of an outside character. The last equation records
factorization on arbitrary double cosets with the unit normalization. -/
structure AdelicLevels.Realizes (c : K.Character V) (p : U.Family V) : Prop where
  level : K.L = U.K
  single : ∀ v (hv : v ∉ V) x, localValue c v x = U.eval v (p.value v hv) x
  product : ∀ g : awayPoints F G V, c (doubleCoset (K.away V) g) =
    ∏ᶠ v : {v : FinitePlace F // v ∉ V}, U.eval v.val (p.value v.val v.property)
      (atPlace F G (.inr v.val) g.val)

/-- Matching at **every** place outside `V`, before passing to almost-everywhere
classes. The embedding at each place uses the endoscopic subgroup in the
ambient L-group and its map to the L-group of the auxiliary group. -/
def MatchesOutside (T : HeckeTransfer U' H' U H) (p' : U'.Family V) (p : U.Family V) : Prop :=
  T.bad ⊆ V ∧ ∀ v (hv : v ∉ V) (h : v ∉ T.bad),
    (T.embedding v h).Matches (p'.value v hv) (p.value v hv)

/-- `c'^V ↦ c^V` in the actual two outside Hecke algebras. -/
def SphericalTransfer (T : HeckeTransfer U' H' U H) (c' : K'.Character V)
    (c : K.Character V) : Prop :=
  ∃ (p' : U'.Family V) (p : U.Family V), AdelicLevels.Realizes c' p' ∧
    AdelicLevels.Realizes c p ∧ MatchesOutside T p' p

end Langlands.Stabilization.Spectral
