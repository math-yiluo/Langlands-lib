import Langlands.Endoscopy.Transfer.Archimedean
import Langlands.GroupScheme.Rational.Characters
import Langlands.Stabilization.Local.WeightedReal.CutoffQuotient
import Langlands.Stabilization.Local.WeightedReal.OrbitalDensity

/-! # The almost compact invariant quotient on a real twisted group -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.Analysis Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff SimultaneousTransfer.PointInstances
  Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {G : GroupScheme (Spec (CommRingCat.of ℝ))} {α : G ≅ G}

/-- Height in the coordinates of a family of invariant rational characters.
`a` is the height of the base point in the chosen twisted chart. -/
def realHeight {n : ℕ}
    (χ : Fin n → {c : rationalCharacters G // characterRestrict α.hom c = c})
    (a : Fin n → ℝ) (x : rationalPoints G) : Fin n → ℝ :=
  fun i => a i + Real.log |(rationalCharacterEval (χ i).val x : ℝ)|

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V (rationalPoints G)]
    (D : SourceData α) (p : Regular α)

/-- The integrand of the archimedean source integral, with the full stabilizer. -/
def sourceRestriction : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G) →ₗ[ℂ]
    (QuotientIntegration.LeftQuotient ((rationalTwist α).centralizer p.val) → ℂ) where
  toFun f := weightedOrbit (rationalTwist α) p.val le_rfl D.ω f.val
  map_add' f g := by
    unfold weightedOrbit
    split
    · funext q
      induction q using Quotient.inductionOn with
      | _ x =>
        exact mul_add (D.ω x : ℂ) (f.val ((rationalTwist α).conj x p.val))
          (g.val ((rationalTwist α).conj x p.val))
    · exact (zero_add _).symm
  map_smul' c f := by
    unfold weightedOrbit
    split
    · funext q
      induction q using Quotient.inductionOn with
      | _ x => exact mul_left_comm (D.ω x : ℂ) c (f.val ((rationalTwist α).conj x p.val))
    · exact (smul_zero _).symm

variable [IsAffineHom G.X.hom] [FiniteDimensional ℝ V]
    [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)] (h : Transfer.Archimedean.OrbitalStatement.{0})

/-- Bundled linear form with value `Transfer.Archimedean.sourceOrbital D p f`. -/
def realSourceForm : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G) →ₗ[ℂ] ℂ :=
  integrateForms (D.orbit p).ν (sourceRestriction V D p) (h.1 G V α D p)

/-- The common regular orbital kernel on compact tests. -/
def realSourceKernel : Submodule ℂ (ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) :=
  ⨅ q : Regular α, LinearMap.ker (realSourceForm V D q h)

/-- The almost compact invariant quotient in the twisted chart. -/
abbrev realIac {n : ℕ}
    (χ : Fin n → {c : rationalCharacters G // characterRestrict α.hom c = c})
    (a : Fin n → ℝ) :=
  almostCompact V (Fin n → ℝ) (realHeight χ a) ⧸
    almostCompactKernel V (Fin n → ℝ) (realHeight χ a) (realSourceKernel V D h)

/-- MW V.1.2, p. 469. The direct regular integrals on almost compact tests are
continuous, detect the kernel of the cutoff presentation, and extend the
compact orbital forms. The quotient carries the compatible product topology. -/
def RealInvariantQuotientStatement : Prop :=
  ∀ (h : Transfer.Archimedean.OrbitalStatement.{0})
    (G : GroupScheme (Spec (CommRingCat.of ℝ))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
    (α : G ≅ G) (D : SourceData α)
    (n : ℕ) (χ : Fin n → {c : rationalCharacters G // characterRestrict α.hom c = c})
    (a : Fin n → ℝ) (hH : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, Fin n → ℝ) ∞ (realHeight χ a)),
    letI := Langlands.AlgebraicGeometry.PointTopology.rationalPoint_t2Space ℝ G
    (∀ p : Regular α, OrbitalDensityStatement.{0,0,0,0,0} V (rationalPoints G) _ (D.orbit p).ν
      (cosetOrbit (rationalTwist α) p.val le_rfl)
      (weightedOrbit (rationalTwist α) p.val le_rfl D.ω (fun _ => 1))) →
    let H := realHeight χ a
    let K := realSourceKernel V D h
    let W := Fin n → ℝ
    letI := testTopology V (rationalPoints G)
    letI := almostCompactTopology V W H
    let I := fun (p : Regular α) (f : almostCompact V W H) =>
      Transfer.twistedOrbitalIntegral (rationalPoints.mapEquiv α) p.val (D.orbit p) D.ω f.val
    (∀ p : Regular α, Continuous (realSourceForm V D p h) ∧
      ∃ L : almostCompact V W H →ₗ[ℂ] ℂ, Continuous L ∧
        L.comp (includeCompactTest V W hH) = realSourceForm V D p h ∧
        (∀ f, Integrable (weightedOrbit (rationalTwist α) p.val le_rfl D.ω f.val)
          (D.orbit p).ν ∧ L f = I p f) ∧
        ∀ b f, sourceOrbital D p (cutoffFamily V W H f b) = b.val (H p.val) * L f) ∧
    (∀ f, f ∈ almostCompactKernel V W H K ↔ ∀ p, I p f = 0) ∧
    IsClosed (K : Set (ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G))) ∧
    ∃ hK : ∀ b, K ≤ K.comap (multiplyByCutoff V W hH b),
      IsClosed (almostCompactKernel V W H K : Set (almostCompact V W H)) ∧
      Topology.IsClosedEmbedding (quotientCutoffs V W H K) ∧
      let M := fun b => K.mapQ K (multiplyByCutoff V W hH b) (hK b)
      Set.range (quotientCutoffs V W H K) = {φ | ∀ b c, M c (φ b) = M b (φ c)}

end Langlands.Stabilization.Local.WeightedReal
