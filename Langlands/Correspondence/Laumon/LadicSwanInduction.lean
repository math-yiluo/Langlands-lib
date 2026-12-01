import Langlands.Correspondence.Laumon.Slopes
import Langlands.WeilDeligne.InductionAlong
import Langlands.ClassFieldTheory.Local.LocalFieldIntegerExtension
import Langlands.LocalField.Extension
import Langlands.FieldTheory.SeparableClosureTower
import Mathlib.RingTheory.DedekindDomain.Different

/-!
# The ℓ-adic Swan conductor of an induced representation

Let `K` be a nonarchimedean local field of characteristic `p > 0`, `Ω` a separable closure of
`K` and `E ⊆ Ω` a finite extension of `K`, with its local-field realization `S`. For a prime
`ℓ ≠ p` and a continuous `ℓ`-adic representation `V` of `Gal(Ω/E)` defined over a finite
extension of `ℚ_ℓ`, the representation of `Gal(Ω/K)` induced along the inclusion
`Gal(Ω/E) ⊆ Gal(Ω/K)` has the Swan conductor (Laumon's `s(V)` of (2.1.2.5), `ladicSwan`)

`sw(Ind V) = f (sw(V) + (δ + 1 − e) dim V)`,

where `e` and `f` are the ramification index and residue degree of `E/K` and `δ` is the exponent
of the different of `E/K`. Serre (*Local Fields*, VI §2, Proposition 4 and its corollary,
printed pp. 101–102) proves the corresponding formula `a(Ind V) = f (a(V) + δ dim V)` for the
Artin conductor; the Swan formula follows by subtracting the tame part `dim V − dim V^I` on both
sides.

## Main definitions and results

* `restrictScalarsHom_injective_intermediateField`: `Gal(Ω/E) → Gal(Ω/K)` is injective.
* `range_restrictScalarsHom_intermediateField`: the image of `Gal(Ω/E)` in `Gal(Ω/K)` is the
  fixing subgroup of `E`; it has index `[E : K]` when `Ω/K` is Galois
  (`index_range_restrictScalarsHom_intermediateField`), hence finite index when `E/K` is finite
  (an instance).
* `LadicSwanInductionStatement`: the induction formula above.
-/

noncomputable section

open IsLocalRing ValuativeRel
open scoped Langlands.ClassFieldTheory.Local
open Langlands.Henniart.LocalNumerical (IsLadicContinuous IsLadicDefinedOverFiniteExtension)

namespace Langlands.Henniart.Laumon

section Restriction

variable (K : Type*) {Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (E : IntermediateField K Ω)

/-- The inclusion `Gal(Ω/E) → Gal(Ω/K)` for an intermediate field `E` of `Ω / K` is injective:
Mathlib's `AlgEquiv.restrictScalarsHom_injective` for the tower `K ⊆ E ⊆ Ω`. -/
theorem restrictScalarsHom_injective_intermediateField :
    Function.Injective (AlgEquiv.restrictScalarsHom K : (Ω ≃ₐ[E] Ω) →* (Ω ≃ₐ[K] Ω)) :=
  AlgEquiv.restrictScalarsHom_injective K

/-- The image of `Gal(Ω/E)` in `Gal(Ω/K)` is the fixing subgroup of `E`. -/
theorem range_restrictScalarsHom_intermediateField :
    (AlgEquiv.restrictScalarsHom K : (Ω ≃ₐ[E] Ω) →* (Ω ≃ₐ[K] Ω)).range = E.fixingSubgroup := by
  ext σ
  constructor
  · rintro ⟨τ, rfl⟩ y
    exact τ.commutes ⟨y.1, y.2⟩
  · intro hσ
    exact ⟨IntermediateField.fixingSubgroupEquiv E ⟨σ, hσ⟩, AlgEquiv.ext fun _ => rfl⟩

/-- The image of `Gal(Ω/E)` in `Gal(Ω/K)` has index `[E : K]` when `Ω / K` is Galois. -/
theorem index_range_restrictScalarsHom_intermediateField [IsGalois K Ω] :
    (AlgEquiv.restrictScalarsHom K : (Ω ≃ₐ[E] Ω) →* (Ω ≃ₐ[K] Ω)).range.index =
      Module.finrank K E := by
  rw [range_restrictScalarsHom_intermediateField,
    ← IntermediateField.finrank_eq_fixingSubgroup_index]

/-- The image of `Gal(Ω/E)` in `Gal(Ω/K)` has finite index when `Ω / K` is Galois and `E / K`
is finite, as induction along the inclusion requires. -/
instance finiteIndex_range_restrictScalarsHom_intermediateField [IsGalois K Ω]
    [FiniteDimensional K E] :
    (AlgEquiv.restrictScalarsHom K : (Ω ≃ₐ[E] Ω) →* (Ω ≃ₐ[K] Ω)).range.FiniteIndex :=
  ⟨by rw [index_range_restrictScalarsHom_intermediateField]; exact Module.finrank_pos.ne'⟩

end Restriction

universe uK uΩ uV

/-- **The ℓ-adic Swan conductor of an induced representation.** Let `K` be a nonarchimedean
local field of characteristic `p`, `Ω` a separable closure of `K`, `E ⊆ Ω` a finite extension
of `K` with local-field realization `S`, and `e` and `f` the ramification index and residue
degree of `E/K`. Some `δ : ℕ` is the exponent of the different of `𝒪[K] → S.Integers`, and for
every prime `ℓ` invertible in the residue field of `K` and every continuous `ℓ`-adic
representation `A` of `Gal(Ω/E)` defined over a finite extension of `ℚ_ℓ`, the representation
induced along `Gal(Ω/E) ⊆ Gal(Ω/K)` satisfies `sw_K(Ind A) = f (sw_E(A) + (δ + 1 − e) dim A)`,
both Swan conductors being Laumon's `s(V)` (Laumon 1987, (2.1.2.5)). This is the Swan form of
Serre, *Local Fields*, VI §2, Proposition 4 and its corollary (printed pp. 101–102), which give
`a_K(Ind A) = f (a_E(A) + δ dim A)` for the Artin conductor. -/
def LadicSwanInductionStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type uK) [Field K] [CharP K p]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (Ω : Type uΩ) [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
    (E : IntermediateField K Ω) [FiniteDimensional K E] (S : LocalField.TopologicalData K E),
    letI := S.topology
    letI := S.valuativeRel
    letI := S.valuativeExtension
    letI := S.localField
    let e := ClassFieldTheory.Local.localRamificationFactor K E
    let f := ClassFieldTheory.Local.localResidueDegree K E
    ∃ δ : ℕ, differentIdeal (𝒪[K]) S.Integers = maximalIdeal S.Integers ^ δ ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], ((ℓ : ℕ) : 𝓀[K]) ≠ 0 →
        ∀ A : FiniteRepresentation.{0, uΩ, uV} (PadicAlgCl ℓ) (Ω ≃ₐ[E] Ω),
          IsLadicContinuous ℓ A → IsLadicDefinedOverFiniteExtension ℓ A →
            ladicSwan (MonoidHom.id (Ω ≃ₐ[K] Ω))
                (FiniteRepresentation.induceAlong (AlgEquiv.restrictScalarsHom K)
                  (restrictScalarsHom_injective_intermediateField K E) A) =
              (f : ℝ) * (ladicSwan (MonoidHom.id (Ω ≃ₐ[E] Ω)) A +
                ((δ : ℝ) + 1 - e) * Module.finrank (PadicAlgCl ℓ) A)

end Langlands.Henniart.Laumon
