import Langlands.Global.InfiniteAdelicComplexTraceForm
import Langlands.Automorphic.GroupSchemeAdaptedCasimirWithForm
import Langlands.Stabilization.Global.HeckeTraceCasimir
import Langlands.Stabilization.Global.HeckeFamilyFrames

/-! # Construction of compatible frames for the fixed-radius spectral comparison -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct Classical
open Langlands.Global Langlands.Global.InfiniteAdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration
open Langlands.Automorphic.GroupSchemeFunctions Langlands.CompactIwasawa
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Spectral.AdelicTwist

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (D : AdelicTwist F G) {K : Subgroup (InfiniteAdelicGroupPoints F G)}

/-- An adapted spanning family whose signed squares realize a weighted trace Casimir. -/
structure TraceFrame (K : Subgroup (InfiniteAdelicGroupPoints F G)) where
  m : ℕ
  Z : Fin m → smoothModel F D.dim
  J : Finset (Fin m)
  adapted : AdaptedFrame D.smooth K Z J
  trace : D.HasTraceCasimir Z J

/-- One closed rational representation suffices for all the Cartan comparisons. -/
theorem nonempty_traceFrame (hG : IsConnectedReductive G) (hK : IsMaximalCompact K) :
    Nonempty (D.TraceFrame K) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G D.smooth
  let := smoothLieGroup F G D.smooth
  let : LieGroup 𝓘(ℝ, smoothModel F D.dim) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  obtain ⟨n, ρ, hρ⟩ := affineLinearEmbeddingStatement F G hG.isAffineHom inferInstance
  obtain ⟨m, Z, J, hspan, hcurve, hc, hB, he⟩ :=
    adelicAdaptedCasimirWithForm F G K D.smooth hG hK ρ hρ
  refine ⟨⟨m, Z, J, ⟨hspan, hcurve, hc⟩, ?_⟩⟩
  refine ⟨(adelicRealTraceForm D.smooth ρ).baseChange ℂ, hB, traceWeight F, fun _ => n,
    complexifiedPlaceRepresentation F ρ, traceWeight_nonneg F, he, ?_⟩
  exact traceForm_placeMatrix_complex F D.smooth ρ

/-- A choice of frame independent of the spectral radius, Hecke class and test function. -/
def traceFrame (hG : IsConnectedReductive G) (hK : IsMaximalCompact K) : D.TraceFrame K :=
  Classical.choice (D.nonempty_traceFrame hG hK)

end Langlands.Stabilization.Spectral.AdelicTwist

namespace Langlands.Stabilization.Global

variable {F : Type} [Field F] [NumberField F]

namespace HeckeDiscrete

variable {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    (D : HeckeDiscrete X)

/-- The geometric part of the spectral frame obtained from maximal compactness. -/
def traceFrame (hK : IsMaximalCompact X.D.K) : D.atInfinity.1.TraceFrame X.D.K :=
  D.atInfinity.1.traceFrame D.reductive hK

/-- Only the common spectral normalization and the height localization of the chosen
frame are required in addition to maximal compactness. -/
def SpectralFrame.ofMaximalCompact (hK : IsMaximalCompact X.D.K) (hN : D.CommonNorms)
    (hm : CanonicalHalfMass D.reductive D.atInfinity.1.smooth (D.traceFrame hK).Z) :
    D.SpectralFrame where
  common := hN
  m := (D.traceFrame hK).m
  Z := (D.traceFrame hK).Z
  J := (D.traceFrame hK).J
  adapted := (D.traceFrame hK).adapted
  casimir := (D.traceFrame hK).trace.hasCartanCasimir
  mass := hm

/-- Compactness of the canonical quotient supplies height localization. -/
def SpectralFrame.ofCompactMaximal [CompactSpace (CanonicalQuotient F X.G)]
    (hK : IsMaximalCompact X.D.K) (hN : D.CommonNorms) : D.SpectralFrame :=
  SpectralFrame.ofMaximalCompact D hK hN (canonicalHalfMass_of_compact D.reductive)

end HeckeDiscrete

namespace HeckeSystem.SimpleFamily

open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL Langlands.Endoscopy.Data

universe u i w

variable {K : Type} [Field K] [NumberField K] [Algebra F K]
  {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} {E : Type i}
  {W : Type w} [Group W] [TopologicalSpace W]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {B : HeckeSystem Z E} {P : HeckeParameter Z K A N} {C' : ℝ → B.Classes}
  (J : B.SimpleFamily P C' L a)

/-- Simultaneous frames with the height estimate required only for the selected families. -/
def framesOfMaximalCompact (hK : ∀ e, IsMaximalCompact (J.stage e).X.D.K)
    (hN : ∀ e, (J.stage e).D.CommonNorms)
    (hm : ∀ e, CanonicalHalfMass (J.stage e).D.reductive (J.stage e).D.atInfinity.1.smooth
      ((J.stage e).D.traceFrame (hK e)).Z) : J.Frames :=
  fun e => HeckeDiscrete.SpectralFrame.ofMaximalCompact (J.stage e).D (hK e) (hN e) (hm e)

/-- The compact-quotient specialization for the simple groups. -/
def framesOfCompactMaximal (hK : ∀ e, IsMaximalCompact (J.stage e).X.D.K)
    (hN : ∀ e, (J.stage e).D.CommonNorms)
    (hc : ∀ e, CompactSpace (CanonicalQuotient F (J.stage e).X.G)) : J.Frames := fun e =>
  letI := hc e
  HeckeDiscrete.SpectralFrame.ofCompactMaximal (J.stage e).D (hK e) (hN e)

end HeckeSystem.SimpleFamily
end Langlands.Stabilization.Global
