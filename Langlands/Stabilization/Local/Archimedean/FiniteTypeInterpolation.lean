import Langlands.Endoscopy.Archimedean.CompactTransfer

/-! # Finite types and unstable interpolation (MW IX.5.6, lemmas bis and ter)

A common finite set of ambient spectral types suffices for all the prescribed distributions
and twists. Projecting further to the unstable part preserves the same bound on types
when the projection preserves spectral support and the evaluations. -/

noncomputable section

open Langlands.Endoscopy.Archimedean.CompactTransfer Classical

namespace Langlands.Stabilization.Local.Archimedean

universe u b v w x y z r

/-- Given generic simultaneous interpolation, obtain one finite set of compact types working
for all twists and inputs. The same set works for interpolation in the kernel of a stable
quotient whenever the specified evaluations depend only on the unstable projection. -/
def FiniteTypeInterpolationStatement : Prop :=
  ∀ {V : Type v} (imag generic : Set V)
      {G : Type w} [AddCommGroup G] [Module ℂ G] {M : Type x} [AddCommGroup M] [Module ℂ M]
      (R : G →ₗ[ℂ] M) (P : Spectrum.{u,b} G)
      {τ : Type y} (types : Finset τ → Submodule ℂ G),
      P.AllowsCuts → P.TypeComparison (fun Ω g => g ∈ types Ω) →
      Function.Injective P.transform →
      ∀ {J : Type z} [Fintype J] (L : J → V → M →ₗ[ℂ] ℂ),
        (∀ z ∈ imag, z ∈ generic → ∀ f : M, ∃ g : G, ∀ j, L j z (R g) = L j z f) →
        (∀ j, ∃ S : Finset P.Label, ∀ z ∈ imag, ∀ g g' : G,
          (∀ p, P.label p ∈ S → P.transform g p = P.transform g' p) →
          L j z (R g) = L j z (R g')) →
        ∃ Ω : Finset τ,
          (∀ z ∈ imag, z ∈ generic → ∀ f : M, ∃ g ∈ types Ω,
            ∀ j, L j z (R g) = L j z f) ∧
          ∀ (U : G →ₗ[ℂ] G) {Q : Type r} [AddCommGroup Q] [Module ℂ Q] (q : G →ₗ[ℂ] Q),
            (∀ S g, P.Supported S g → P.Supported S (U g)) →
            (∀ g, q (U g) = 0) →
            (∀ j, ∀ z ∈ imag, ∀ g, L j z (R (U g)) = L j z (R g)) →
            ∀ z ∈ imag, z ∈ generic → ∀ f : M, ∃ g ∈ types Ω,
              q g = 0 ∧ ∀ j, L j z (R g) = L j z f

end Langlands.Stabilization.Local.Archimedean
