import Langlands.Endoscopy.GeometricTransfer.KJet
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! # Continuous derivatives on the real K-space orbital quotient -/

open Filter Topology Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer KOrbital
open scoped ContDiff

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] KOrbital.Component.norm KOrbital.Component.normedSpace

/-- Pointwise limits along the punctured real line and weak derivatives
of all orders on the K-space. The last assertion localizes the derivative
by testing away from the specified semisimple support. -/
def KOrbitalDerivativesStatement : Prop :=
  ∀ (K : MW.KSpace) (C : KOrbital.Data K), (∀ i, FiniteDimensional ℝ (C i).V) →
    (∀ (b : ℝ → KOrbital.I C →L[ℂ] ℂ) (u : KOrbital.I C → ℂ),
      (∀ f, Tendsto (fun s => b s f) (𝓝[≠] 0) (𝓝 (u f))) →
      ∃! δ : KOrbital.I C →L[ℂ] ℂ, ∀ f, δ f = u f) ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (a : E → KOrbital.I C →L[ℂ] ℂ), (∀ f, ContDiff ℝ ∞ (fun x => a x f)) →
      ∀ (x : E) (n : ℕ) (d : Fin n → E),
        ∃! δ : KOrbital.I C →L[ℂ] ℂ,
          (∀ f, δ f = iteratedFDeriv ℝ n (fun y => a y f) x d) ∧
          ∀ (U : Set E) (O : Set K.points), closure U ∈ 𝓝 x →
            (∀ i, OrbitRepresentatives (K.θ i) (part O i)) →
            (∀ f ∈ (invariant C).away (locus O), ∀ᶠ y in 𝓝[U] x,
              a y ((invariant C).proj f) = 0) → δ ∈ geomOver C O

end Langlands.Stabilization.Ordinary.Local
