import Langlands.Algebra.FiniteUnitNorm
import Langlands.AnthropicFLT.P2M.Sol.S_IsAdicComplete_of_finite_of_isNoetherianRing
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.LocalRing.ResidueField.Defs

/-!
# Unit norms in finite algebras over complete local rings

Let `O` be a complete noetherian local ring with finite residue field and `B` a commutative
`O`-algebra that is finite as an `O`-module. If `s` is an involutive ring automorphism of `B`
preserving `𝔪 B`, and `τ - s(τ)` is a unit for some `τ ∈ B`, then every `s`-fixed unit of `B`
is a norm `s(w) w` of a unit (`isUnitNormSurjective_of_moduleFinite`).
See `ModuleFiniteUnitNorm.md`.
-/

namespace Langlands.Algebra

open IsLocalRing

variable {O B : Type*} [CommRing O] [CommRing B] [Algebra O B]

variable (O B) in
/-- The extension `𝔪 B` of the maximal ideal `𝔪` of a local ring `O` to an `O`-algebra `B`. -/
def extendedMaximalIdeal [IsLocalRing O] : Ideal B :=
  (maximalIdeal O).map (algebraMap O B)

theorem algebraMap_mem_extendedMaximalIdeal [IsLocalRing O] {a : O} (ha : a ∈ maximalIdeal O) :
    algebraMap O B a ∈ extendedMaximalIdeal O B :=
  Ideal.mem_map_of_mem _ ha

/-- A ring automorphism of `B` preserves the extension `p B` of an ideal `p` of `O` as soon as
it maps the images of the elements of `p` into `p B`. -/
theorem map_mem_map_of_map_algebraMap_mem (s : B ≃+* B) {p : Ideal O}
    (h : ∀ a ∈ p, s (algebraMap O B a) ∈ p.map (algebraMap O B)) :
    ∀ x ∈ p.map (algebraMap O B), s x ∈ p.map (algebraMap O B) := by
  intro x hx
  have hle : p.map (algebraMap O B) ≤ (p.map (algebraMap O B)).comap (s : B →+* B) :=
    Ideal.map_le_iff_le_comap.2 fun a ha => h a ha
  exact hle hx

/-- If `O` is local with finite residue field and `B` is a finite `O`-module, then `B ⧸ 𝔪 B` is
finite. -/
theorem finite_quotient_extendedMaximalIdeal [IsLocalRing O] [Finite (ResidueField O)]
    [Module.Finite O B] : Finite (B ⧸ extendedMaximalIdeal O B) := by
  unfold extendedMaximalIdeal
  have : Finite (O ⧸ maximalIdeal O) := ‹Finite (ResidueField O)›
  have : Module.Finite O (B ⧸ (maximalIdeal O).map (algebraMap O B)) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ O _).toLinearMap
      (Ideal.Quotient.mkₐ_surjective O _)
  have : Module.Finite (O ⧸ maximalIdeal O) (B ⧸ (maximalIdeal O).map (algebraMap O B)) :=
    Module.Finite.of_restrictScalars_finite O _ _
  exact Module.finite_of_finite (O ⧸ maximalIdeal O)

/-- A finite algebra over a complete noetherian local ring is complete along `𝔪 B`. -/
theorem isAdicComplete_extendedMaximalIdeal [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] [Module.Finite O B] :
    IsAdicComplete (extendedMaximalIdeal O B) B := by
  have : IsAdicComplete (maximalIdeal O) B :=
    P2MW.S_IsAdicComplete_of_finite_of_isNoetherianRing.solution (maximalIdeal O) B
  exact (IsAdicComplete.map_algebraMap_iff (maximalIdeal O) B).2 this

/-- **Unit norms in a finite algebra over a complete local ring.** Let `O` be a complete
noetherian local ring with finite residue field, `B` a commutative `O`-algebra that is finite as
an `O`-module, `s` an involutive ring automorphism of `B` preserving `𝔪 B`, and `τ ∈ B` with
`τ - s(τ)` a unit. Then every `s`-fixed unit of `B` is a norm `s(w) w` of a unit. -/
theorem isUnitNormSurjective_of_moduleFinite [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)] [Module.Finite O B]
    (s : B ≃+* B) (hs : ∀ x, s (s x) = x)
    (hI : ∀ x ∈ extendedMaximalIdeal O B, s x ∈ extendedMaximalIdeal O B)
    {τ : B} (hτ : IsUnit (τ - s τ)) : IsUnitNormSurjective s := by
  have := isAdicComplete_extendedMaximalIdeal (O := O) (B := B)
  have := finite_quotient_extendedMaximalIdeal (O := O) (B := B)
  exact isUnitNormSurjective_of_isAdicComplete_of_finite s _ hs hI hτ

end Langlands.Algebra
