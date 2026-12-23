import Langlands.Stabilization.Ordinary.Local.BoundedBlockApproximation
import Mathlib.GroupTheory.SemidirectProduct

/-! # The twisted power condition in Arthur III, Lemma 8.2 -/

open Langlands.Global
open Langlands.Global.AdelicFunctoriality.FiniteExtension (SplitsCompletelyAt)
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

noncomputable section

namespace Langlands.Stabilization.Ordinary.Local

universe u v w

namespace BlockApproximation

variable {F : Type v} [Field F] {E : Type u} [Field E] [NumberField E] [Algebra F E]

/-- The Galois group acts entrywise on each rational block. -/
def action (F : Type v) [Field F] (E : Type u) [Field E] [NumberField E]
    [Algebra F E] (n : ℕ) : (E ≃ₐ[F] E) →* MulAut (RationalGL E n) where
  toFun σ := Units.mapEquiv σ.toRingEquiv.mapMatrix.toMulEquiv
  map_one' := by ext g i j; rfl
  map_mul' _ _ := by ext g i j; rfl

/-- The left components of all powers of the rational twisted point, localized
at one place above the base place, lie in a compact set. -/
def boundedPowers {n : ℕ} (σ : E ≃ₐ[F] E) (g : RationalGL E n) (v : FinitePlace E) : Prop :=
  let x : RationalGL E n ⋊[action F E n] (E ≃ₐ[F] E) := ⟨g, σ⟩
  ∃ C : Set (FiniteLocalGL E n v), IsCompact C ∧ ∀ k : ℤ,
    Matrix.GeneralLinearGroup.map (algebraMap E (FiniteCompletion E v)) (x ^ k).left ∈ C

end BlockApproximation

open BlockApproximation

/-- Vanishing on an open locus in twisted block coordinates under the bounded
power condition above the nonsplit places away from `V`. -/
def TwistedBlockVanishingStatement : Prop :=
  ∀ (F : Type v) [Field F] [NumberField F] (E : Type u) [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] (σ : E ≃ₐ[F] E) (V : Finset (FinitePlace F))
    (S : Finset (FinitePlace E)), (∀ v, v ∈ S ↔ v.under (𝓞 F) ∈ V) →
    ∀ (I : Type w) [Finite I] (n : I → ℕ) (O : Set (∀ i, LocalBlock S (n i)))
      (e : (∀ i, LocalBlock S (n i)) → ℂ), IsOpen O → ContinuousOn e O →
      (∀ g : ∀ i, RationalGL E (n i),
        (∀ v : FinitePlace E, v.under (𝓞 F) ∉ V →
          ¬SplitsCompletelyAt (N := E) (v.under (𝓞 F)) → ∀ i, boundedPowers σ (g i) v) →
        (fun i => diagonal S (n i) (g i)) ∈ O → e (fun i => diagonal S (n i) (g i)) = 0) →
      ∀ x ∈ O, e x = 0

end Langlands.Stabilization.Ordinary.Local
