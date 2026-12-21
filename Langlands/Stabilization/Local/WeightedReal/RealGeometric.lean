import Langlands.Endoscopy.GeometricTransfer.ArchLocalization
import Langlands.Stabilization.Local.WeightedReal.RealInvariantQuotient

/-! # Real geometric distributions and almost compact tests -/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Set
open Langlands.Analysis Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff Topology Distributions
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- The chart topology is a complex vector space topology. Multiplication
by `I` acts by postcomposition in each chart. -/
theorem testTopology_complex (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (X : Type*) [TopologicalSpace X] [T2Space X] [ChartedSpace V X]
    [IsManifold 𝓘(ℝ, V) ∞ X] :
    @ContinuousSMul ℂ (ManifoldTestFunction 𝓘(ℝ, V) X) _ _ (testTopology V X) := by
  let := testTopology V X
  let T := ManifoldTestFunction 𝓘(ℝ, V) X
  have : IsTopologicalAddGroup T := isTopologicalAddGroup_sInf fun _ ⟨_, ht, _, _⟩ => ht
  have : ContinuousSMul ℝ T := continuousSMul_sInf fun _ ⟨_, _, ht, _⟩ => ht
  have : LocallyConvexSpace ℝ T := .sInf fun _ ⟨_, _, _, ht⟩ => ht
  let m : T →ₗ[ℂ] T := Complex.I • LinearMap.id
  have hm : Continuous m := by
    rw [continuous_iff_le_induced]
    refine sInf_le ⟨?_, isTopologicalAddGroup_induced m, continuousSMul_induced (m.restrictScalars ℝ),
      LocallyConvexSpace.induced (m.restrictScalars ℝ)⟩
    intro p
    rw [continuous_induced_rng]
    let i := ManifoldTestFunction.ofOpenChartTest 𝓘(ℝ, V) p
    have hi : Continuous i := continuous_sInf_rng.mpr fun _ ht => ht.1 p
    let B := TestFunction.postcompCLM (Ω := ManifoldTestFunction.openChartTarget 𝓘(ℝ, V) p)
      (n := ⊤) (ContinuousLinearMap.mul ℂ ℂ Complex.I)
    have e : m ∘ i = i ∘ B := by
      funext g
      change Complex.I • i g = i (Complex.I • g)
      rw [map_smul]
    rw [e]
    exact hi.comp B.continuous
  constructor
  have e : (fun p : ℂ × T => p.1 • p.2) =
      fun p => p.1.re • p.2 + p.1.im • m p.2 := by
    funext p
    change p.1 • p.2 = p.1.re • p.2 + p.1.im • (Complex.I • p.2)
    rw [← algebraMap_smul ℂ p.1.re, ← algebraMap_smul ℂ p.1.im, smul_smul, ← add_smul]
    exact congrArg (· • p.2) (Complex.re_add_im p.1).symm
  rw [e]
  exact ((Complex.continuous_re.comp continuous_fst).smul continuous_snd).add
    ((Complex.continuous_im.comp continuous_fst).smul (hm.comp continuous_snd))

variable {G : GroupScheme (Spec (CommRingCat.of ℝ))} {α : G ≅ G}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
  (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
  (D : SourceData α) (h : Transfer.Archimedean.OrbitalStatement.{0})

/-- Real twisted orbital tests in the measure frame of the source data. -/
def realArchOrbital : ArchOrbital :=
  letI := Langlands.AlgebraicGeometry.PointTopology.rationalPoint_t2Space ℝ G
  { tests := { Test := ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)
               haar := measureFrame
               Index := Regular α
               orbital := fun p => realSourceForm V D p h }
    topology := testTopology V (rationalPoints G)
    addGroup := isTopologicalAddGroup_sInf fun _ ⟨_, ht, _, _⟩ => ht
    smul := testTopology_complex V (rationalPoints G)
    X := rationalPoints G
    value := (manifoldTestFunctions 𝓘(ℝ, V) (rationalPoints G)).subtype }

/-- Twisted rational conjugacy class in the chosen real chart. -/
def realOrbit (α : G ≅ G) (y : rationalPoints G) : Set (rationalPoints G) :=
  range fun x => (rationalTwist α).conj x y

/-- MW I.5.2 and V.1.3, the continuous dual with finite orbit support. -/
abbrev realGeom := (realArchOrbital V D h).geometric (realOrbit α)

/-- MW V.1.3, p. 474. Extend every geometric distribution from `I` to
`I_ac` in a linear way and compute it using any cutoff equal to one
near the heights of a supporting set. -/
def RealGeometricExtensionStatement : Prop :=
  ∀ (h : Transfer.Archimedean.OrbitalStatement.{0})
    (G : GroupScheme (Spec (CommRingCat.of ℝ))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
    (α : G ≅ G) (D : SourceData α)
    (n : ℕ) (χ : Fin n → {c : rationalCharacters G // characterRestrict α.hom c = c})
    (a : Fin n → ℝ) (hH : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, Fin n → ℝ) ∞ (realHeight χ a)),
    letI := Langlands.AlgebraicGeometry.PointTopology.rationalPoint_t2Space ℝ G
    let H := realHeight χ a
    let W := Fin n → ℝ
    let A := realArchOrbital V D h
    let N := almostCompactKernel V W H (realSourceKernel V D h)
    letI := almostCompactTopology V W H
    ∃! T : realGeom V D h →ₗ[ℂ] (realIac V D h χ a →L[ℂ] ℂ),
      (∀ δ f, T δ (N.mkQ (includeCompactTest V W hH f)) = δ.val (A.proj f)) ∧
      ∀ δ (S : Set (rationalPoints G)), δ.val ∈ A.supported S →
        ∀ b : ManifoldTestFunction 𝓘(ℝ, W) W, (∀ x ∈ S, ∀ᶠ z in 𝓝 (H x), b.val z = 1) →
        ∀ f, T δ (N.mkQ f) = δ.val (A.proj (cutoffFamily V W H f b))

end Langlands.Stabilization.Local.WeightedReal
