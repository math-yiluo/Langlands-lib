import Langlands.Stabilization.Local.Archimedean.RationalTheta
import Langlands.Stabilization.Local.WeightedReal.CompactFiniteTests
import Langlands.Stabilization.Local.WeightedReal.RealOrbitalPairing
import Langlands.Stabilization.Local.WeightedReal.OrbitalCutoff

/-! # Compact real weighted orbital integrals (MW IX.5.13) -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Analysis
open Langlands.AlgebraicGeometry.PointTopology Langlands.HarmonicAnalysis
open SimultaneousTransfer
open scoped CategoryTheory.MonObj Manifold ContDiff SimultaneousTransfer.PointInstances
  Transfer.Archimedean

namespace Langlands.Stabilization.Local.Archimedean
open WeightedReal

universe u

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

local instance realLocallyCompact (H : GroupScheme (Spec (CommRingCat.of ℝ)))
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] : LocallyCompactSpace (rationalPoints H) :=
  rationalPoint_locallyCompactSpace ℝ H

variable {M : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffine M.X.left]
  [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom] (τ : M ≅ M)
  (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [ChartedSpace W (rationalPoints M)] [IsManifold 𝓘(ℝ, W) ∞ (rationalPoints M)]

/-- Coordinate data for one ambient group above a fixed real twisted Levi.
`realize` writes the test space in compact finite manifold coordinates. -/
structure WeightedAmbient (T : Tests.{0,0}) where
  G : GroupScheme (Spec (CommRingCat.of ℝ))
  [aff : IsAffine G.X.left]
  [lft : LocallyOfFiniteType G.X.hom]
  [affHom : IsAffineHom G.X.hom]
  θ : G ≅ G
  D : LeviChart θ τ
  E : Type
  [norm : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [fd : FiniteDimensional ℝ E]
  [meas : MeasurableSpace E]
  [borel : BorelSpace E]
  R : Finset E
  a : Submodule ℝ E
  X : RealJData D R a
  w : rationalPoints G →* ℂˣ
  dg : Measure (rationalPoints G)
  [haar : dg.IsHaarMeasure]
  V : Type
  [normV : NormedAddCommGroup V]
  [spaceV : NormedSpace ℝ V]
  [chart : ChartedSpace V (rationalPoints G)]
  K : Type
  r : K → rationalPoints G → rationalPoints G
  realize : T.Test ≃ₗ[ℂ] compactFiniteTests V r
  integrable : ∀ (t : OrbitalDatum X.neutral) (f : ManifoldTestFunction 𝓘(ℝ, W) (rationalPoints M)),
    Integrable (weightedOrbit (rationalTwist τ) t.point (X.neutral_le t.point)
      (leviCharacter D w) f) t.orbit.ν

attribute [instance] WeightedAmbient.aff WeightedAmbient.lft WeightedAmbient.affHom
  WeightedAmbient.norm WeightedAmbient.inner WeightedAmbient.fd WeightedAmbient.meas
  WeightedAmbient.borel WeightedAmbient.haar WeightedAmbient.normV WeightedAmbient.spaceV
  WeightedAmbient.chart

variable {τ W}
namespace WeightedAmbient
variable {T : Tests.{0,0}} (Y : WeightedAmbient τ W T)

/-- Raw quotient integrals on the fixed real Levi in the measure coordinates of each datum. -/
abbrev form := orbitalForm (rationalTwist τ) Y.X.neutral Y.X.neutral_le (leviCharacter Y.D Y.w)
  (manifoldTestFunctions 𝓘(ℝ, W) (rationalPoints M)).subtype Y.integrable

/-- The space of orbital distributions before tensoring with the dual Haar line. -/
abbrev span := orbitalSpan Y.form

abbrev Pairing := Y.span ⊗[ℂ] HaarLine.Dual (rationalPoints M) →ₗ[ℂ]
  (ManifoldTestFunction 𝓘(ℝ, Y.V) (rationalPoints Y.G) ⊗[ℂ]
    HaarLine.Mes (rationalPoints Y.G) →ₗ[ℂ] ℂ)

/-- The Levi distribution at the given centralizer measure, in the Levi Haar
coordinate of the datum (MW I.2.4 and II.1.5). -/
def generator (t : OrbitalDatum Y.X.neutral) : Y.span :=
  (realDiscriminantRoot τ t.point : ℂ) • (⟨Y.form t, mem_orbitalSpan Y.form t⟩ : Y.span)

/-- Characterization on normalized generators by the modified limit of MW V.1.3. -/
def Evaluates (P : Y.Pairing) : Prop :=
  ∀ (t : OrbitalDatum Y.X.neutral) (dg : Measure (rationalPoints Y.G)) [dg.IsHaarMeasure]
    (f : ManifoldTestFunction 𝓘(ℝ, Y.V) (rationalPoints Y.G)),
    P (Y.generator t ⊗ₜ HaarLine.dualVec _ t.dg)
      (f ⊗ₜ HaarLine.vec _ dg) = weightedJ Y.X Y.w t.point dg t.orbit.dh f

/-- Hypotheses of the real pairing theorem. -/
def Regular : Prop :=
  Continuous (fun x => (Y.w x : ℂ)) ∧
  (∀ p : rationalPoints M, IsLocallyClosed {q | (rationalTwist τ).IsConjugate ⊤ p q}) ∧
  (∀ (p y : rationalPoints M), ∃ e : Y.X.neutral p ≃ₜ* Y.X.neutral ((rationalTwist τ).conj y p),
    ∀ c : Y.X.neutral p, (e c : rationalPoints M) = y⁻¹ * c * y) ∧
  (∀ p : rationalPoints M,
    ((Y.X.neutral p).subgroupOf ((rationalTwist τ).centralizer p)).FiniteIndex) ∧
  ElementLaws Y.V Y.X Y.w

/-- The real weighted pairing in fixed measure coordinates, restricted to finite tests. -/
def J (h : ∃! P, Y.Evaluates P) (dm : Measure (rationalPoints M)) [dm.IsHaarMeasure]
    (S : Submodule ℂ (ManifoldTestFunction 𝓘(ℝ, W) (rationalPoints M) →ₗ[ℂ] ℂ))
    (e : S = Y.span) : S →ₗ[ℂ] T.Test →ₗ[ℂ] ℂ :=
  let L := (TensorProduct.mk ℂ _ _).flip (HaarLine.vec _ Y.dg)
  let N := (TensorProduct.mk ℂ _ _).flip (HaarLine.dualVec _ dm)
  let U := (compactFiniteTests Y.V Y.r).subtype.comp Y.realize.toLinearMap
  (LinearMap.lcomp ℂ ℂ (L.comp U)).comp (h.exists.choose.comp
    (N.comp (Submodule.inclusion e.le)))

end WeightedAmbient

/-- The compact saturation condition from IX.5.13 (3), with distributional support. -/
def HasRealOrbitalBound
    {S : Submodule ℂ (ManifoldTestFunction 𝓘(ℝ, W) (rationalPoints M) →ₗ[ℂ] ℂ)}
    (τ : M ≅ M) (F : S → ℂ) : Prop :=
  ∃ C : Set (rationalPoints M), IsCompact C ∧ ∀ δ : S,
    Disjoint (orbitalTestSupport δ.val)
      {x | ∃ y, ∃ p ∈ C, x = (rationalTwist τ).conj y p} → F δ = 0

variable {Idx : Type u} [PartialOrder Idx] [Fintype Idx] {A : Idx → Tests.{0,0}}
  (C : CompactSystem A) (Y : ∀ L, WeightedAmbient τ W (A L))
  (h : ∀ L, ∃! P, (Y L).Evaluates P)
  (dm : Measure (rationalPoints M)) [dm.IsHaarMeasure]
  (S : Submodule ℂ (ManifoldTestFunction 𝓘(ℝ, W) (rationalPoints M) →ₗ[ℂ] ℂ))
  (e : ∀ L, S = (Y L).span)

/-- IX.5.13 (1) on tests. The lower terms use the linear representatives of `CompactSystem`. -/
def realCompactIntegral (δ : S) (G : Idx) : (A G).Test →ₗ[ℂ] ℂ :=
  rationalTheta C (fun L => (Y L).J (h L) dm S (e L) δ) G

/-- Existence of the real input pairing, linearity in the orbital distribution and
propagation of the support bound to the compact variant, before descent. -/
def RealCompactIntegralStatement : Prop :=
  ∀ {M : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom] (τ : M ≅ M)
    (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [ChartedSpace W (rationalPoints M)] [IsManifold 𝓘(ℝ, W) ∞ (rationalPoints M)]
    {Idx : Type u} [PartialOrder Idx] [Fintype Idx] {A : Idx → Tests.{0,0}}
    (C : CompactSystem A) (Y : ∀ L, WeightedAmbient τ W (A L)),
    (∀ L, (Y L).Regular → ∃! P, (Y L).Evaluates P) ∧
    ∀ (h : ∀ L, ∃! P, (Y L).Evaluates P)
      (dm : Measure (rationalPoints M)) [dm.IsHaarMeasure]
      (S : Submodule ℂ (ManifoldTestFunction 𝓘(ℝ, W) (rationalPoints M) →ₗ[ℂ] ℂ))
      (e : ∀ L, S = (Y L).span),
      (∀ G, IsLinearMap ℂ (fun δ => realCompactIntegral C Y h dm S e δ G)) ∧
      ((∀ G (f : (A G).Test), HasRealOrbitalBound τ
          (fun δ : S => (Y G).J (h G) dm S (e G) δ f)) →
        ∀ G (f : (A G).Test), HasRealOrbitalBound τ
          (fun δ : S => realCompactIntegral C Y h dm S e δ G f))

end Langlands.Stabilization.Local.Archimedean
