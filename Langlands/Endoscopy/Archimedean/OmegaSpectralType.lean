import Langlands.Endoscopy.Archimedean.PrimarySpectralCharacter
import Langlands.Endoscopy.Archimedean.SpectralCartan
import Langlands.Endoscopy.Archimedean.TwistedSpectralOrbit

/-! # The shifted spectral type of an omega-representation -/

noncomputable section
open Langlands.RealReductive Langlands.Archimedean Langlands.Algebra.LieEnvelopingEquiv
open scoped TensorProduct

namespace Langlands.Endoscopy.Archimedean
open SpectralChamber

attribute [local instance 100] LieRing.ofAssociativeRing

universe d u v w a b c

/-- The intersection with the shifted fixed space, expressed using the actual
parameters of a character of the enveloping center. -/
def SpectralCartan.HasType {ι : Type a} {M : Type b} {N : Type c}
    [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N}
    {L : Type d} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L} (C : SpectralCartan P H)
    {θ : P.Aut} (κ : M →ₗ[ℝ] ℂ) (χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) →ₐ[ℂ] ℂ)
    (t : SpectralType P θ) : Prop :=
  ∀ y : FixedForm P θ, typeOf P θ y = t ↔ κ + y.val ∈ C.coords '' parameterSet H χ

/-- Given a full cocharacter realization and a chamber-preserving action
of the twist in those coordinates, a common infinitesimal character yields
one spectral type, which in turn recovers that character. -/
def OmegaSpectralTypeStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G), R.IsInnerType →
    ∀ {D : Type v} [TopologicalSpace D] (B : TwistedSpace G D), B.IsTopological →
    ∀ p : D, (∃ n : ℕ, 0 < n ∧ ∀ z ∈ Subgroup.center G, (B.ad p)^[n] z = z) →
    ∀ ω : G →* ℂ, Continuous ω →
      (∀ z ∈ connectedComponentIn {z | z ∈ Subgroup.center G ∧ B.ad p z = z} 1, ω z = 1) →
    ∃ (A : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra) (η : centralDual R.complexLieAlgebra),
      IsTwistedDifferential R B p A ∧
      (∀ X : R.lieAlgebra, HasDerivAt (fun t : ℝ => ω (R.exp (t • X)))
        (η.val ((1 : ℂ) ⊗ₜ[ℝ] X)) 0) ∧
      (∃! δ, IsCentralShift (complex A) η δ) ∧
      ∀ δ, IsCentralShift (complex A) η δ →
      ∀ {ι : Type a} {M : Type b} {N : Type c} [AddCommGroup M] [Module ℝ M]
        [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N) [Finite ι]
        [P.IsCrystallographic] (f : Module.Dual ℝ M), (∀ i, f (P.root i) ≠ 0) →
      ∀ θ : P.Aut, (∀ i, 0 < f (P.root i) ↔ 0 < f (θ • P.root i)) →
      ∀ (H : LieSubalgebra ℂ R.complexLieAlgebra) (C : SpectralCartan P H), C.Full →
      ∀ T, IsCartanRepresentative H (center (enveloping (complex A))) T →
        (∀ m, T (C.cochar m) = C.cochar (θ • m)) →
        let κ := C.coords (δ.val.comp H.incl.toLinearMap)
        (∀ χ ψ (t : SpectralType P θ), C.HasType κ χ t → C.HasType κ ψ t → χ = ψ) ∧
        ∀ π : OmegaRepresentation.{u,v,w} B ω, Nontrivial π.ordinary.Space →
          π.AdmissibleFinite R → ∀ χ, CommonInfinitesimalCharacter R π.ordinary χ →
          ∃! t : SpectralType P θ, C.HasType κ χ t

end Langlands.Endoscopy.Archimedean
