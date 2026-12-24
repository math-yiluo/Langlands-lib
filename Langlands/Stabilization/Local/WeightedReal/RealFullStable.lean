import Langlands.Endoscopy.GeometricTransfer.KDiagram

/-! # Stable full-Levi integrals on the real auxiliary quotients -/

noncomputable section

open Filter Langlands Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer Transfer.Archimedean GeometricTransfer ArchIntegrals
open scoped CategoryTheory.MonObj TensorProduct Manifold ContDiff SimultaneousTransfer.PointInstances
  Transfer.Archimedean RealStable

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.Stabilization.Local.WeightedReal

variable (Y : RealStable) (U : Set Y.points)

abbrev realAuxTests := (upstairs Y.S Y.W Y.k).Q ⊗[ℂ] HaarLine.Mes Y.points
abbrev realAuxDists := auxiliaryOver Y.S Y.W Y.k U ⊗[ℂ] HaarLine.DualMes Y.points

/-- Stabilization of tests leaves the downstairs measure unchanged. -/
def realStabilize : realAuxTests Y →ₗ[ℂ] Y.measuredTests :=
  TensorProduct.map (stabilize Y.S Y.W Y.k Y.T).toLinearMap LinearMap.id

/-- Inclusion of stable distributions over a union with finite orbit representatives. -/
def realForgetStable (R : OrbitRepresentatives Y.θ U) :
    Y.measuredOver U →ₗ[ℂ] realAuxDists Y U :=
  TensorProduct.map (forgetStable Y.S Y.W Y.k Y.T R) LinearMap.id

/-- Full-Levi invariant evaluation upstairs with the prescribed central character. -/
def realAuxInvariant := HaarLine.pairing (D := ↥(auxiliaryOver Y.S Y.W Y.k U))
  (V := (upstairs Y.S Y.W Y.k).Q) Y.dh
  ((upstairs Y.S Y.W Y.k).pairMap (auxiliaryOver Y.S Y.W Y.k U))

/-- Evaluation on the stable quotient itself. -/
def realStableValue := HaarLine.pairing (D := ↥(Y.stableOver U)) (V := Y.SI) Y.dh
  (Y.orbital.pairMap (Y.stableOver U))

/-- For the full Levi the stable correction sum is empty. Evaluate the underlying
invariant functional on the test and contract the downstairs Haar lines. -/
def realFullStable := HaarLine.pairing (D := ↥(Y.stableOver U))
  (V := (upstairs Y.S Y.W Y.k).Q) Y.dh
  ((stabilize Y.S Y.W Y.k Y.T).toLinearMap.dualMap.comp
    (Y.orbital.pairMap (Y.stableOver U)))

/-- Full-Levi stability, the regular formula, local determination by regular
values and the image of the measured inclusion on geometric distributions. -/
def RealFullStableStatement : Prop :=
  ∀ (Y : RealStable) (U : Set Y.points),
    Function.Surjective (realStabilize Y) ∧
    (∀ (d : Y.measuredOver U) (f : realAuxTests Y),
      realFullStable Y U d f = realStableValue Y U d (realStabilize Y f)) ∧
    (∀ (p : Regular Y.φ) (d : Y.stableOver U), d.val.toLinearMap = Y.orbital.tests.eval p →
      ∀ (m : HaarLine.DualMes Y.points) (g : (aux Y.S Y.W).tests) (n : HaarLine.Mes Y.points),
        realFullStable Y U (d ⊗ₜ[ℂ] m) ((upstairs Y.S Y.W Y.k).proj g ⊗ₜ[ℂ] n) =
          m n * ∑ q ∈ (Y.T p).reps, individual Y.S Y.W Y.k q g) ∧
    (∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      (τ : Y.points → P), Continuous τ → ContMDiff 𝓘(ℝ, Y.W) 𝓘(ℝ, P) ∞ (τ ∘ Y.E.project) →
      (∀ (p : Regular Y.φ) x, τ ((rationalTwist Y.θ).conj x (Y.E.project p.val)) =
        τ (Y.E.project p.val)) →
      (∀ p q : Regular Y.φ, geometricConjugate Y.φ p.val q.val →
        τ (Y.E.project q.val) = τ (Y.E.project p.val)) →
      ∀ S : Set P, IsClosed S → overSemisimple Y.θ U ⊆ τ ⁻¹' S →
      ∀ (f : realAuxTests Y) (g : Y.measuredTests),
        (∀ᶠ p in near (fun p : Regular Y.φ => τ (Y.E.project p.val)) S,
          Y.orbital.tests.eval p (Y.measuredCoord (realStabilize Y f)) =
            Y.orbital.tests.eval p (Y.measuredCoord g)) →
        ∀ d : Y.measuredOver U, realFullStable Y U d f = realStableValue Y U d g) ∧
    ∀ R : OrbitRepresentatives Y.θ U,
      Function.Injective (realForgetStable Y U R) ∧
      (∀ (d : Y.measuredOver U) (f : realAuxTests Y),
        realFullStable Y U d f = realAuxInvariant Y U (realForgetStable Y U R d) f) ∧
      ∀ d : realAuxDists Y U,
        (∀ f : realAuxTests Y, realStabilize Y f = 0 → realAuxInvariant Y U d f = 0) ↔
        ∃! e : Y.measuredOver U, realForgetStable Y U R e = d

#check RealFullStableStatement

end Langlands.Stabilization.Local.WeightedReal
