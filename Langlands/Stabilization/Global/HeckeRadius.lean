import Langlands.Stabilization.Global.HeckeDetection
import Langlands.TraceFormula.TwistedDiscrete.FrameAverage

/-! # Infinitesimal characters on ordinary Hecke fibres -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Manifold ContDiff
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Analysis Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {K : Subgroup (InfiniteAdelicGroupPoints F G)}
  {Y : Fin n → smoothModel F d} {J : Finset (Fin n)}

/-- Evaluation at the central signed sum of squares of the adapted frame. -/
def AdaptedFrame.signedValue (hY : AdaptedFrame hs K Y J)
    (ν : CanonicalInfinitesimalCharacter F G hs) : ℂ :=
  ν ⟨signedSquares hs Y J, hY.2.2⟩

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Global.HeckeDiscrete

open Spectral

variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] (D : HeckeDiscrete X)

local notation "H" => AdelicGroupPoints F X.G
local notation "ρ" => canonicalL2RightAction F X.G centralSplitTorusCharacter D.reductive
local notation "hρ" => norm_canonicalL2RightAction D.reductive
local notation "Πinf" => archimedeanAction ρ hρ (ContinuousMonoidHom.toMonoidHom (ofInfinite F X.G))

/-- Norms at the initial set of places, used to compare all levels under `CommonNorms`. -/
def atInfinity : Σ τ : AdelicTwist F X.G, AdelicSpectralNorms τ :=
  ⟨(D.level X.V (Finset.Subset.refl _)).twist, (D.level X.V (Finset.Subset.refl _)).norms⟩

variable {Q : Type*} (q : ↥(X.U.CA X.D) → Q) (t : ℝ) (c : Q)

private def selectedAt (N : Σ τ : AdelicTwist F X.G, AdelicSpectralNorms τ) (p : D.Parts) : Prop :=
  ∃ ν : CanonicalInfinitesimalCharacter F X.G N.1.smooth, N.2.imaginarySize ν = t ∧
    ∃ (U W : Subgroup H) (u : H → ℂ),
      p ∈ canonicalSelectedParts F X.G D.reductive N.1.smooth ν U W u

private theorem selectedAt_of_mem (hN : D.CommonNorms) (p : D.Parts) (hp : p ∈ D.parts q t c) :
    D.selectedAt t D.atInfinity p := by
  obtain ⟨S, hS, a, ha⟩ := hp
  have he : (⟨(D.level S hS).twist, (D.level S hS).norms⟩ :
      Σ τ : AdelicTwist F X.G, AdelicSpectralNorms τ) = D.atInfinity :=
    hN S hS X.V (Finset.Subset.refl _)
  rw [← he]
  exact ⟨a.val.val.1, a.property.1, CanonicalSelectedTrace.outside (G := X.G) X.U.K S,
    awayPoints F X.G S, ((D.level S hS).label a.val).c, ha⟩

variable {d n : ℕ} {hs : SmoothOfRelativeDimension d X.G.X.hom}
  {Y : Fin n → smoothModel F d} {J : Finset (Fin n)}

theorem signedAction_of_selected (hY : AdaptedFrame hs X.D.K Y J)
    {ν : CanonicalInfinitesimalCharacter F X.G hs}
    {U W : Subgroup H} {u : H → ℂ} (p : D.Parts)
    (hp : p ∈ canonicalSelectedParts F X.G D.reductive hs ν U W u) :
    SignedAction hs Y J Πinf (D.copyOf p).space (hY.signedValue ν) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F X.G hs
  let := smoothLieGroup F X.G hs
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F X.G) := LieGroup.of_le (n := ∞) (by simp)
  have hw := (D.copyOf p).irreducible
  have he : (⟨isotypicPart ρ hρ (D.copyOf p).space, _, hw, rfl⟩ : D.Parts) = p :=
    Subtype.ext (D.regular.part_model p)
  rw [← he] at hp
  unfold canonicalSelectedParts at hp
  have hsel := (isotypicPart_mem_selectedParts_iff hw).mp hp
  exact hsel.2.2.1 ⟨signedSquares hs Y J, hY.2.2⟩

/-- The canonical action ignores the split component removed by the
norm-one projection. In particular the two elliptic operators agree. -/
theorem sameEllipticOperator_of_projection
    (R : CountedDiscreteSpectrum hs ρ) (Z : Fin R.n → smoothModel F d)
    (hR : R.X = normOneTangent hs D.reductive ∘ Z) : D.SameEllipticOperator R Z := by
  intro y hy
  have he : (boundedAction ρ hρ).comp (normOneEnd D.reductive) = boundedAction ρ hρ := by
    apply MonoidHom.ext
    intro g
    apply ContinuousLinearMap.ext
    exact canonical_action_projection D.reductive g
  rw [hR]
  have hh := ellipticVector_normOne hs D.reductive Z (boundedAction ρ hρ) y hy
  rw [he] at hh
  exact hh

/-- A lower bound at the given imaginary radius controls every copy in the
fibre, regardless of the quotient used on unramified families. -/
theorem hasSignedBound_of_radius (hN : D.CommonNorms)
    {Z : Fin n → smoothModel F D.atInfinity.1.dim}
    (hZ : AdaptedFrame D.atInfinity.1.smooth X.D.K Z J)
    (h : ∃ C : ℝ, ∀ ν, D.atInfinity.2.imaginarySize ν = t → -C ≤ (hZ.signedValue ν).re) :
    D.HasSignedBound D.atInfinity.1.smooth Z J (D.parts q t c) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, ?_⟩
  intro p hp
  obtain ⟨ν, ht, U, W, u, hsel⟩ := D.selectedAt_of_mem q t c hN p hp
  exact ⟨_, hC ν ht, D.signedAction_of_selected hZ p hsel⟩

theorem hasSpectralBound_of_radius (hN : D.CommonNorms)
    (R : CountedDiscreteSpectrum D.atInfinity.1.smooth ρ)
    {Z : Fin R.n → smoothModel F D.atInfinity.1.dim} {I : Finset (Fin R.n)}
    (hZ : AdaptedFrame D.atInfinity.1.smooth X.D.K Z I)
    (hR : R.X = normOneTangent D.atInfinity.1.smooth D.reductive ∘ Z)
    (h : ∃ C : ℝ, ∀ ν, D.atInfinity.2.imaginarySize ν = t → -C ≤ (hZ.signedValue ν).re)
    (b : X.D.Bound) : D.HasSpectralBound R (D.parts q t c) b :=
  D.hasSpectralBound_of_signed R hZ (D.sameEllipticOperator_of_projection R Z hR)
    (D.hasSignedBound_of_radius q t c hN hZ h) b

end Langlands.Stabilization.Global.HeckeDiscrete
