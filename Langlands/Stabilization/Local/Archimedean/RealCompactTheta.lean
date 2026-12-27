import Langlands.Stabilization.Local.Archimedean.RationalTheta

/-! # Compact theta with rational or ordinary leading term (MW IX.5.9–12) -/

noncomputable section
open Classical Finset Langlands.Endoscopy.SimultaneousTransfer
namespace Langlands.Stabilization.Local.Archimedean

universe u v w t r y z

variable {ι : Type w} [PartialOrder ι] [Fintype ι] {A : ι → Tests.{u,v}}
  (C : CompactSystem A) {V : Type t} [AddCommGroup V] [Module ℂ V]
  (φ : ∀ G, (A G).Test →ₗ[ℂ] V)

/-- The kernel condition at a single Levi in the induction of IX.5.14. -/
def KillsOrbitalKernel (G : ι) : Prop :=
  ∀ f, (A G).classOf f = 0 → rationalTheta C φ G f = 0

/-- Quotient criterion, equivariance on the specified differences, uniform finite-type
control, and the comparison of the two recursions on tests. -/
def RealCompactThetaStatement : Prop :=
  ∀ {ι : Type w} [PartialOrder ι] [Fintype ι] {A : ι → Tests.{u,v}}
    (C : CompactSystem A) {V : Type t} [AddCommGroup V] [Module ℂ V]
    (φ : ∀ G, (A G).Test →ₗ[ℂ] V),
    (∀ G, KillsOrbitalKernel C φ G ↔
      ∀ f, C.compactTheta φ G ((A G).classOf f) = rationalTheta C φ G f) ∧
    (∀ {Y : ι → Type r} (δ : ∀ G, Y G → (A G).Test) (q : ∀ G, Y G → ∀ L, (A L).Test),
      RationalConjugation C φ δ q → ∀ G, (∀ L, L < G → KillsOrbitalKernel C φ L) →
        ∀ y, rationalTheta C φ G (δ G y) = 0) ∧
    (∀ {κ : ι → Type y} {τ : Type z} (types : ∀ G, Finset (κ G) → Submodule ℂ (A G).Test)
      (out : Finset τ → Submodule ℂ V), Monotone out →
      (∀ G Ω, ∃ F, types G Ω ≤ (out F).comap (φ G)) →
      (∀ L G, L < G → ∀ Ω, ∃ F, types G Ω ≤
        ((types L F).map (A L).classOf).comap (C.cφ L G)) →
      ∀ G, (∀ L, L < G → KillsOrbitalKernel C φ L) →
        ∀ Ω, ∃ F, types G Ω ≤ (out F).comap (rationalTheta C φ G)) ∧
    ∀ {W : ι → Type r} [∀ L, AddCommGroup (W L)] [∀ L, Module ℂ (W L)]
      (φrat : ∀ L G, (A G).Test →ₗ[ℂ] W L) (θrat : ∀ L, W L →ₗ[ℂ] V),
      (∀ G f, φ G f = ∑ L, θrat L (φrat L G f)) →
      ∀ G f, rationalTheta C φ G f = ∑ L, θrat L (rationalTheta C (φrat L) G f)

end Langlands.Stabilization.Local.Archimedean
