import Langlands.Endoscopy.GeometricTransfer.KJet
import Langlands.Endoscopy.GeometricTransfer.ArchRay

/-! # Taylor distributions from one-sided real orbital families -/

open Filter Topology Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer KOrbital
open scoped ContDiff

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] KOrbital.Component.norm KOrbital.Component.normedSpace

/-- One-sided smooth germs on individual tests give continuous Taylor
functionals, even if the extensions are not chosen linearly. In particular
the continuity field of an orbital ray follows from the other fields. -/
def KOrbitalRayStatement : Prop :=
  ∀ (K : MW.KSpace) (C : KOrbital.Data K), (∀ i, FiniteDimensional ℝ (C i).V) →
    (∀ (a : ℝ → KOrbital.I C →L[ℂ] ℂ) (F : KOrbital.I C → ℝ → ℂ),
      (∀ f, ContDiffAt ℝ ∞ (F f) 0) →
      (∀ f, ∀ᶠ t in 𝓝[>] (0 : ℝ), F f t = a t f) →
      ∃! D : ℕ → KOrbital.I C →L[ℂ] ℂ,
        (∀ n f, D n f = RayJet.coeff (F f) n) ∧
        ∀ O : Set K.points, (∀ i, OrbitRepresentatives (K.θ i) (part O i)) →
          (∀ f ∈ (invariant C).away (locus O), ∀ᶠ t in 𝓝[>] (0 : ℝ),
            a t ((invariant C).proj f) = 0) → ∀ n, D n ∈ geomOver C O) ∧
    ∀ (p : ℝ → (invariant C).tests.Index) (F : KOrbital.I C → ℝ → ℂ),
      (∀ f, ContDiffAt ℝ ∞ (F f) 0) →
      (∀ f, ∀ᶠ t in 𝓝[>] (0 : ℝ), F f t = (invariant C).tests.eval (p t) f) →
      ∃ R : (invariant C).Ray, R.point = p ∧ R.extend = F

end Langlands.Stabilization.Ordinary.Local
