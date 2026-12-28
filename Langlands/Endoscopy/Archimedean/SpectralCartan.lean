import Langlands.Algebra.HarishChandra.RegularCorootOrbit
import Langlands.Representation.RealReductive.InducedInfinitesimalCharacterStatement
import Mathlib.LinearAlgebra.RootSystem.WeylGroup

/-! # Levi infinitesimal characters in ambient cocharacter coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Archimedean
open Langlands.Algebra.HarishChandra Langlands.RealReductive

universe u v w a

variable {ι : Type u} {M : Type v} {N : Type w} [AddCommGroup M] [Module ℝ M]
  [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N)
  {L : Type a} [LieRing L] [LieAlgebra ℂ L] (H : LieSubalgebra ℂ L)

/-- The real cocharacter space maps into a complex Cartan of a Levi. The roots
of the ambient pairing are the ambient coroots. -/
structure SpectralCartan where
  split : IsSplitCartan H
  cochar : M →ₗ[ℝ] H
  spans : Submodule.span ℂ (Set.range cochar) = ⊤
  roots : ∀ α h, IsNormalizedCoroot (H := H) α h →
    ∃ i, cochar (P.root i) = h ∧ ∀ m, α (cochar m) = (P.coroot' i m : ℂ)

namespace SpectralCartan

variable {P H} (C : SpectralCartan P H)

/-- Restrict a complex Cartan weight to the real cocharacter space. -/
def coords (Λ : H →ₗ[ℂ] ℂ) : M →ₗ[ℝ] ℂ := (Λ.restrictScalars ℝ).comp C.cochar

/-- Every ambient coroot occurs in the given Lie algebra. -/
def Full : Prop := ∀ i, ∃ α, IsNormalizedCoroot (H := H) α (C.cochar (P.root i)) ∧
  ∀ m, α (C.cochar m) = (P.coroot' i m : ℂ)

end SpectralCartan

/-- The character of the enveloping center determines an ambient orbit.
For the full root system this orbit determines the character as well. -/
def SpectralCartanStatement : Prop :=
  ∀ {ι : Type u} {M : Type v} {N : Type w} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N)
    {L : Type a} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (H : LieSubalgebra ℂ L) (C : SpectralCartan P H),
    Function.Injective C.coords ∧
    (∀ Λ : H →ₗ[ℂ] ℂ, ∃! χ, IsHarishChandraParameter H Λ χ) ∧
    (∀ Λ Λ' χ, IsHarishChandraParameter H Λ χ → IsHarishChandraParameter H Λ' χ →
      ∃ w : P.weylGroup, ∀ m, C.coords Λ' m = C.coords Λ (w • m)) ∧
    (C.Full →
      (∀ Λ Λ' χ χ', IsHarishChandraParameter H Λ χ → IsHarishChandraParameter H Λ' χ' →
        (∃ w : P.weylGroup, ∀ m, C.coords Λ' m = C.coords Λ (w • m)) → χ = χ') ∧
      ∀ η : L →ₗ[ℂ] ℂ, (∀ X Y : L, η ⁅X, Y⁆ = 0) → ∀ w : P.weylGroup, ∀ m,
        η (C.cochar (w • m) : L) = η (C.cochar m : L))

end Langlands.Endoscopy.Archimedean
