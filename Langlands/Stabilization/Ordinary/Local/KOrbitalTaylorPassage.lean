import Langlands.Endoscopy.GeometricTransfer.ArchOrbitLimits
import Langlands.Endoscopy.GeometricTransfer.KJet
import Langlands.Stabilization.Local.WeightedReal.KRealExtension

/-! # Recovering geometric values from weighted one-sided regular sums -/

noncomputable section
open Filter Topology Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer KOrbital
open Langlands.Stabilization.Local.WeightedReal
open scoped ContDiff TensorProduct SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] KOrbital.Component.norm KOrbital.Component.normedSpace

variable {K : MW.KSpace} (C : KOrbital.Data K)

/-- A finite sum on the regular indices. The support and the weights may
both depend on the positive parameter. -/
def kOrbitalSum (w : ℝ → (Σ i, Regular (K.θ i)) →₀ ℂ)
    (v : (Σ i, Regular (K.θ i)) → ℂ) (t : ℝ) : ℂ :=
  ∑ p ∈ (w t).support, w t p * v p

/-- All active indices approach compact sets over the specified locus,
with the orbit limits of these sets still over that locus. -/
def kOrbitalApproach (O : Set K.points) (w : ℝ → (Σ i, Regular (K.θ i)) →₀ ℂ) : Prop :=
  ∀ i : K.family.Index,
    letI := (C i).affine
    letI := (C i).finiteType
    ∃ S : Set (C i).orbital.X,
    IsCompact S ∧ S ⊆ overSemisimple (K.θ i) (part O i) ∧
    ArchTest.orbitLimits (ArchIntegrals.invariantRelation (K.θ i)) S ⊆
      overSemisimple (K.θ i) (part O i) ∧
    ∀ V ∈ 𝓝ˢ S, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ p : Regular (K.θ i),
      ⟨i, p⟩ ∈ (w t).support → p.val ∈ V

/-- A scalar smooth extension of the finite sums on a right germ. -/
def kOrbitalExpansion (w : ℝ → (Σ i, Regular (K.θ i)) →₀ ℂ)
    (v : (Σ i, Regular (K.θ i)) → ℂ) (g : ℝ → ℂ) : Prop :=
  ContDiffAt ℝ ∞ g 0 ∧ g =ᶠ[𝓝[>] (0 : ℝ)] kOrbitalSum w v

/-- The measured value on the `n`th coefficient, with a given dual measure. -/
def kCoefficientValue {ι : Type} (O : ι → Set K.points) (j : ι)
    (D : ℕ → geomOver C (O j)) (F : Module.Dual ℂ (kGeomFamily C O ⊗[ℂ] DualMes C))
    (n : ℕ) (m : DualMes C) : ℂ :=
  F (kGeomInclude C O j (D n ⊗ₜ[ℂ] m))

/-- The coefficient rule on quotient tests and the corresponding measured
formula and comparison for locally represented values. -/
def kTaylorEvaluation {ι : Type} (O : ι → Set K.points) (j : ι)
    (w : ℝ → (Σ i, Regular (K.θ i)) →₀ ℂ) (D : ℕ → geomOver C (O j)) : Prop :=
  (∀ (f : KOrbital.I C) g, kOrbitalExpansion w
    (fun p => (invariant C).tests.eval p f) g →
    ∀ n, (D n).val f = RayJet.coeff g n) ∧
  ∀ v F, kRepresents C O v F →
    (∃ g, kOrbitalExpansion w v g) ∧
    (∀ g, kOrbitalExpansion w v g → ∀ n (m : DualMes C),
      kCoefficientValue C O j D F n m = m (vector C) * RayJet.coeff g n) ∧
    ∀ v' F', kRepresents C O v' F' →
      kOrbitalSum w v =ᶠ[𝓝[>] (0 : ℝ)] kOrbitalSum w v' →
      ∀ n (m : DualMes C), kCoefficientValue C O j D F n m = kCoefficientValue C O j D F' n m

/-- Taylor coefficients of regular sums as geometric inputs in the
representative formulas of Mœglin–Waldspurger V.1.11. -/
def KOrbitalTaylorPassageStatement : Prop :=
  ∀ (ι : Type) (K : MW.KSpace) (C : KOrbital.Data K), (∀ i, FiniteDimensional ℝ (C i).V) →
    ∀ (O : ι → Set K.points) (j : ι),
      (∀ i, OrbitRepresentatives (K.θ i) (part (O j) i)) →
      ∀ w, kOrbitalApproach C (O j) w →
        (∀ f : KOrbital.I C, ∃ g, kOrbitalExpansion w
          (fun p => (invariant C).tests.eval p f) g) →
        ∃! D : ℕ → geomOver C (O j), kTaylorEvaluation C O j w D

end Langlands.Stabilization.Ordinary.Local
