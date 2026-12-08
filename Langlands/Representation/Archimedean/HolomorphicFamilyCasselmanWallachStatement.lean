import Langlands.Analysis.Meromorphic.AnalyticSystems
import Langlands.Representation.Archimedean.CoverSchwartzSpace
import Langlands.Representation.Archimedean.HolomorphicInducedFamily
import Langlands.Representation.Archimedean.SmoothHilbert
import Langlands.Representation.RealReductive.InnerType
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Holomorphic families in the Casselman–Wallach theorem -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean

open Langlands.Analysis.Meromorphic Langlands.RealReductive MeasureTheory
open scoped Manifold ContDiff

universe uA uG uCover uV uLie uModel uE

section Data

variable {𝔸 : Type uA} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {Gcov : Type uCover} [Group Gcov] [TopologicalSpace Gcov] [IsTopologicalGroup Gcov]
  (p : Gcov →* G) (P : ParabolicPair R)
  {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (σ : P.coverM p →* (V →L[ℂ] V))

/-- The inducing data of an irreducible unitary Hilbert representation with finite
multiplicities for the compact subgroup of the inducing group. -/
def IsAdmissibleUnitaryInducingData : Prop :=
  IsContinuousRepresentation σ ∧ IsTopologicallyIrreducible σ ∧
    IsAdmissible σ (inducingCompact p P) ∧ ∀ (m : P.coverM p) (v : V), ‖σ m v‖ = ‖v‖

section Lifting

variable {𝔤 : Type uLie} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
  {H : Type uModel} [TopologicalSpace H] (I : ModelWithCorners ℝ 𝔤 H)
  [ChartedSpace H Gcov] [LieGroup I ∞ Gcov]
  {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (π : Gcov →* (E →L[ℂ] E))

/-- The smooth charts on the cover are compatible with projection to the exponential charts
on the linear group. -/
def HasCompatibleCoverCharts : Prop :=
  letI := RealReductive.moduleNormedRing 𝔸
  letI := RealReductive.moduleNormedAlgebra 𝔸
  letI := R.expChartedSpace
  IsLocalDiffeomorph I 𝓘(ℝ, R.lieAlgebra) ∞ (p : Gcov → G)

/-- A compact-finite intertwiner at `ν` commutes with the compact action and with
differentiation of actual induced sections and target orbits along lifted exponential curves. -/
def IsCompactFamilyIntertwinerAt (ν : P.ComplexDual)
    (T : inducedFamilyKFinite p P σ →ₗ[ℂ] DerivativeSmoothVectors I π) : Prop :=
  (∀ (k : R.coverMaximalCompact p) (v : inducedFamilyKFinite p P σ),
    T (inducedFamilyKFiniteAction p P σ k v) =
      DerivativeSmoothVectors.representation I π (k : Gcov) (T v)) ∧
  ∀ v : inducedFamilyKFinite p P σ,
    ∃ F : P.inducedSmooth p σ ν, RealizesInducedFamilyVector p P σ F v.val ∧
      ∀ X : R.lieAlgebra, ∃ w : inducedFamilyKFinite p P σ,
        (∀ k : R.coverMaximalCompact p,
          HasDerivAt
            (fun t : ℝ => F.val ((R.coverOneParameter p X (Multiplicative.ofAdd t))⁻¹ * k))
            (w.val k) 0) ∧
        HasDerivAt (fun t : ℝ => π (R.coverOneParameter p X (Multiplicative.ofAdd t))
          (DerivativeSmoothVectors.derivativeCLM I π [] (T v)))
          (DerivativeSmoothVectors.derivativeCLM I π [] (T w)) 0

/-- Agreement on compact-finite vectors and equivariance for the group action
transported by restriction of normalized sections to the lifted maximal compact. -/
def IsExtendedCompactIntertwinerAt (ν : P.ComplexDual)
    (T : inducedFamilyKFinite p P σ →ₗ[ℂ] DerivativeSmoothVectors I π)
    (S : InducedFamilyCompactPicture p P σ →L[ℂ] DerivativeSmoothVectors I π) : Prop :=
  (∀ v : inducedFamilyKFinite p P σ, S v.val = T v) ∧
  ∀ v : InducedFamilyCompactPicture p P σ,
    ∃ F : P.inducedSmooth p σ ν, RealizesInducedFamilyVector p P σ F v ∧
      ∀ a : Gcov, ∃ w : InducedFamilyCompactPicture p P σ,
        (∀ k : R.coverMaximalCompact p, w k = F.val (a⁻¹ * k)) ∧
        S w = DerivativeSmoothVectors.representation I π a (S v)

/-- The holomorphic lifting conclusion for the inducing data and compatible smooth
cover charts fixed here. This includes joint continuity of evaluation. -/
def HasHolomorphicInducedFamilyLifting : Prop :=
  IsContinuousRepresentation π →
    ∀ (Ω : Set P.ComplexDual)
      (T : P.ComplexDual → inducedFamilyKFinite p P σ →ₗ[ℂ] DerivativeSmoothVectors I π),
      IsOpen Ω →
      (∀ ν ∈ Ω, IsCompactFamilyIntertwinerAt p P σ I π ν (T ν)) →
      (∀ v, IsHolomorphicOn 𝓘(ℂ, P.ComplexDual) (fun ν => T ν v) Ω) →
      ∃ S : P.ComplexDual → InducedFamilyCompactPicture p P σ →L[ℂ] DerivativeSmoothVectors I π,
        (∀ ν ∈ Ω, IsExtendedCompactIntertwinerAt p P σ I π ν (T ν) (S ν)) ∧
        (∀ v, IsHolomorphicOn 𝓘(ℂ, P.ComplexDual) (fun ν => S ν v) Ω) ∧
        ContinuousOn (fun νv : P.ComplexDual × InducedFamilyCompactPicture p P σ =>
          S νv.1 νv.2) (Ω ×ˢ Set.univ)

end Lifting

/-- The value of the integrated action of a Schwartz function on an induced section,
in the compact picture. Each evaluation on the compact group is an absolutely
convergent Bochner integral in the coefficient space. -/
def IsIntegratedInducedFamilyAction [MeasurableSpace Gcov] (μ : Measure Gcov)
    {ν : P.ComplexDual} (f : CoverSchwartzSpace R p μ) (F : P.inducedSmooth p σ ν)
    (v : InducedFamilyCompactPicture p P σ) : Prop :=
  ∀ k : R.coverMaximalCompact p,
    Integrable (fun g : Gcov => f.val g • F.val (g⁻¹ * k)) μ ∧
    (∫ g, f.val g • F.val (g⁻¹ * k) ∂μ) = v k

/-- The holomorphic Schwartz preimage conclusion, using any Borel Haar measure on the
cover. The generator is chosen after the compact parameter set. -/
def HasHolomorphicSchwartzPreimages : Prop :=
  letI : MeasurableSpace Gcov := borel Gcov
  ∀ μ : Measure Gcov, μ.IsHaarMeasure →
    ∀ Q : Set P.ComplexDual, IsCompact Q →
      ∃ (ξ : inducedFamilyKFinite p P σ) (U : Set P.ComplexDual)
        (F : P.ComplexDual → InducedFamilyCompactPicture p P σ →L[ℂ] CoverSchwartzSpace R p μ),
        IsOpen U ∧ Q ⊆ U ∧
        ContinuousOn (fun νv : P.ComplexDual × InducedFamilyCompactPicture p P σ =>
          F νv.1 νv.2) (U ×ˢ Set.univ) ∧
        (∀ v, IsHolomorphicOn 𝓘(ℂ, P.ComplexDual) (fun ν => F ν v) U) ∧
        ∀ ν ∈ U, ∃ ξν : P.inducedSmooth p σ ν, RealizesInducedFamilyVector p P σ ξν ξ.val ∧
          ∀ v, IsIntegratedInducedFamilyAction p P σ μ (F ν v) ξν v

end Data

/-- Bernstein–Krötz Theorem 11.7 for finite central covers of real reductive groups
of inner type, including the identity cover. The charts are compatible with the projection. -/
def HolomorphicFamilyLiftingStatement : Prop :=
  ∀ {𝔸 : Type uA} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G)
    {Gcov : Type uCover} [Group Gcov] [TopologicalSpace Gcov] [IsTopologicalGroup Gcov]
    (p : Gcov →* G) (P : ParabolicPair R)
    {V : Type uV} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (σ : P.coverM p →* (V →L[ℂ] V))
    {𝔤 : Type uLie} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    {H : Type uModel} [TopologicalSpace H] (I : ModelWithCorners ℝ 𝔤 H)
    [ChartedSpace H Gcov] [LieGroup I ∞ Gcov]
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (π : Gcov →* (E →L[ℂ] E)),
    R.IsInnerType → IsFiniteCentralCover p → HasCompatibleCoverCharts (R := R) p I →
    IsAdmissibleUnitaryInducingData p P σ → HasHolomorphicInducedFamilyLifting p P σ I π

/-- Bernstein–Krötz Theorem 11.6 with the generator of Theorem 11.5, for finite central
covers of real reductive groups of inner type, including the identity cover. -/
def HolomorphicSchwartzPreimagesStatement : Prop :=
  ∀ {𝔸 : Type uA} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G)
    {Gcov : Type uCover} [Group Gcov] [TopologicalSpace Gcov] [IsTopologicalGroup Gcov]
    (p : Gcov →* G) (P : ParabolicPair R)
    {V : Type uV} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (σ : P.coverM p →* (V →L[ℂ] V)),
    R.IsInnerType → IsFiniteCentralCover p → IsAdmissibleUnitaryInducingData p P σ →
    HasHolomorphicSchwartzPreimages p P σ

end Langlands.Archimedean
