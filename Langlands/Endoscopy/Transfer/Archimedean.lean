import Langlands.Endoscopy.Transfer.Orbital
import Langlands.Analysis.ManifoldTestDistribution
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-! # Orbital integrals on real and complex points -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold
namespace Langlands.Endoscopy.Transfer.Archimedean
open Langlands.Analysis Langlands.GroupScheme QuotientIntegration SimultaneousTransfer
open Langlands.AlgebraicGeometry.PointTopology
open scoped SimultaneousTransfer.PointInstances
universe u

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

section Instances
variable {F : Type u} [RCLike F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

scoped instance groupTopology : IsTopologicalGroup (rationalPoints G) :=
  rationalPoint_isTopologicalGroup F G

scoped instance countableTopology : SecondCountableTopology (rationalPoints G) := by
  let : SecondCountableTopology (RingPoint F G.X F) :=
    affineSchemePointSecondCountability F F G.X
  exact (rationalPointHomeomorph F G.X).isEmbedding.secondCountableTopology

end Instances

section Data
variable {F : Type u} [RCLike F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType J.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ}

/-- Haar and quotient measures for the full stabilizers of regular elements. -/
structure Measures (α : G ≅ G) where
  dg : Measure (rationalPoints G)
  [haar : dg.IsHaarMeasure]
  orbit : ∀ p : Regular α, OrbitMeasure dg ((rationalTwist α).centralizer p.val)

attribute [instance] Measures.haar

/-- Transport of Haar measures by conjugation on stabilizers. -/
def Measures.Transport (M : Measures α) (p q : Regular α) (x : rationalPoints G) : Prop :=
  ∃ e : (rationalTwist α).centralizer p.val ≃ₜ* (rationalTwist α).centralizer q.val,
    (∀ z, (e z).val = x⁻¹ * z.val * x) ∧ MeasurePreserving e (M.orbit p).dh (M.orbit q).dh

/-- A source chart with its twisting character. -/
structure SourceData (α : G ≅ G) extends Measures α where
  reductive : IsConnectedReductive G
  finiteOrder : FiniteGeometricOuterOrder α
  «ω» : rationalPoints G →* ℂˣ
  continuous : Continuous (fun x => («ω» x : ℂ))

/-- Measures upstairs and the character of the auxiliary central torus. -/
structure StableData (E : Auxiliary θ φ) extends Measures φ where
  χ : rationalPoints E.C.toGrp →* ℂˣ
  continuous : Continuous (fun c => (χ c : ℂ))

/-- Coherence for central translation and rational conjugation on the extension. -/
def StableData.Coherent (S : StableData E) : Prop :=
  ∀ (p q : Regular φ) (c : rationalPoints E.C.toGrp) (x : rationalPoints J),
    E.includeCenter c * (rationalTwist φ).conj x p.val = q.val → S.Transport p q x

variable {V W : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace V (rationalPoints G)] [ChartedSpace W (rationalPoints J)]

/-- Smooth functions upstairs with central character and support compact modulo the kernel. -/
def auxiliaryTests (S : StableData E) (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [ChartedSpace W (rationalPoints J)] : Submodule ℂ (rationalPoints J → ℂ) where
  carrier := {g | ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, ℂ) ∞ g ∧
    (∀ c y, g (E.includeCenter c * y) = ((S.χ c)⁻¹ : ℂˣ).val * g y) ∧
    ∃ K : Set (rationalPoints H), IsCompact K ∧ ∀ y, g y ≠ 0 → E.project y ∈ K}
  zero_mem' := ⟨contMDiff_const, by simp, ∅, isCompact_empty, by simp⟩
  add_mem' := by
    rintro f g ⟨hf, cf, K, hK, sf⟩ ⟨hg, cg, L, hL, sg⟩
    refine ⟨hf.add hg, ?_, K ∪ L, hK.union hL, ?_⟩
    · intro c y
      simp only [Pi.add_apply, cf, cg, mul_add]
    · intro y hy
      by_cases h : f y = 0
      · exact Or.inr (sg y (by simpa [h] using hy))
      · exact Or.inl (sf y h)
  smul_mem' := by
    rintro a f ⟨hf, cf, K, hK, sf⟩
    refine ⟨((a • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).contDiff.contMDiff.comp hf,
      ?_, K, hK, ?_⟩
    · intro c y
      simp only [Pi.smul_apply, cf, smul_eq_mul, mul_left_comm a]
    · exact fun y h => sf y (fun hy => h (by simp [hy]))

/-- The raw twisted orbital integral on the source Lie group. -/
def sourceOrbital (D : SourceData α) (p : Regular α)
    (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) : ℂ :=
  twistedOrbitalIntegral (rationalPoints.mapEquiv α) p.val (D.orbit p) D.ω f.val

/-- Sum over the rational orbits upstairs, using quotient measures upstairs. -/
def stableOrbitalIntegral (S : StableData E) (δ : Regular φ) (T : StableRepresentatives φ δ)
    (g : auxiliaryTests S W) : ℂ :=
  ∑ q ∈ T.reps, twistedOrbitalIntegral (rationalPoints.mapEquiv φ) q.val (S.orbit q) 1 g.val

end Data

/-- Absolute convergence for compactly supported smooth source tests and for
auxiliary tests with compact support modulo the kernel, and stable covariance. -/
def OrbitalStatement : Prop :=
  (∀ {F : Type u} [RCLike F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
    (α : G ≅ G) (D : SourceData α) (p : Regular α)
    (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)),
      Integrable (weightedOrbit (rationalTwist α) p.val le_rfl D.ω f.val) (D.orbit p).ν) ∧
  ∀ {F : Type u} [RCLike F] (H J : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine H.X.left] [IsAffine J.X.left] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [ChartedSpace W (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
    (θ : H ≅ H) (φ : J ≅ J) (E : Auxiliary θ φ) (S : StableData E),
      (∀ (p : Regular φ) (g : auxiliaryTests S W),
        Integrable (weightedOrbit (rationalTwist φ) p.val le_rfl 1 g.val) (S.orbit p).ν) ∧
      (S.Coherent → ∀ (p q : Regular φ) (R : StableRepresentatives φ p)
        (T : StableRepresentatives φ q) (c : rationalPoints E.C.toGrp),
        geometricConjugate φ (E.includeCenter c * p.val) q.val → ∀ g : auxiliaryTests S W,
        stableOrbitalIntegral S q T g = ((S.χ c)⁻¹ : ℂˣ).val * stableOrbitalIntegral S p R g)

end Langlands.Endoscopy.Transfer.Archimedean
