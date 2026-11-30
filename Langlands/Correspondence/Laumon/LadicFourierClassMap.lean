import Langlands.Correspondence.HenniartLadicClassRepresentative
import Langlands.Correspondence.Laumon.IrreducibleSwanFromLastBreak
import Langlands.Correspondence.Laumon.LadicSwanRankShift

/-! # Reduction of the numerical Fourier bijection to the map on irreducible classes -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Henniart.Laumon

open FiniteRepresentation LocalNumerical
open scoped MonoidAlgebra ValuativeRel

universe uK uΩ uV

section Slopes

variable (K : Type uK) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  (Ω : Type uΩ) [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  (ℓ : ℕ) [Fact ℓ.Prime]

/-- The absolute Galois action of a continuous finite-model irreducible ℓ-adic
representation has the single slope `sw(A) / rank(A)`. -/
theorem absolute_slopeSupport_eq_singleton
    (hℓ : (ℓ : 𝓀[K]) ≠ 0) (ι : PadicAlgCl ℓ →+* ℂ)
    (A : FiniteRepresentation.{0, uΩ, uV} (PadicAlgCl ℓ) (Ω ≃ₐ[K] Ω))
    (hc : IsLadicContinuous ℓ A) (hf : IsLadicDefinedOverFiniteExtension ℓ A)
    (hi : A.representation.IsIrreducible) :
    slopeSupport (MonoidHom.id (Ω ≃ₐ[K] Ω)) A =
      {ladicSwan (MonoidHom.id (Ω ≃ₐ[K] Ω)) A / (A.rank : ℝ)} := by
  let : A.representation.IsIrreducible := hi
  let : Nontrivial A := IsSimpleModule.nontrivial (PadicAlgCl ℓ)[Ω ≃ₐ[K] Ω] A.representation.asModule
  have hr : 0 < A.rank := Module.finrank_pos
  obtain ⟨hWc, hWi⟩ := ladicScalarExtension_restrict_isContinuous_isIrreducible K Ω ℓ hℓ ι A hc hf hi
  rw [ladicSwan_eq_rank_mul_galoisLastBreak K Ω ℓ A hc hi ι hWc hWi,
    mul_div_cancel_left₀ _ (by exact_mod_cast hr.ne' : (A.rank : ℝ) ≠ 0)]
  ext μ
  change (slopeSummand (MonoidHom.id (Ω ≃ₐ[K] Ω)) A μ ≠ ⊥) ↔
    μ = ladicGaloisLastBreak K Ω ℓ A
  rw [slopeSummand_eq_ite_ladicGaloisLastBreak K Ω ℓ A hc hi ι hWc hWi]
  by_cases hμ : μ = ladicGaloisLastBreak K Ω ℓ A
  · rw [ite_eq_left hμ]
    exact iff_of_true top_ne_bot hμ
  · rw [ite_eq_right hμ]
    exact iff_of_false (fun h => h rfl) hμ

end Slopes

/-- A local Fourier map on the irreducible classes over the Laurent series
field gives the numerical bijection once it satisfies the rank, Swan, image
and unramified twist laws. The comparison of the class-side Swan exponent
with the slope-weighted Swan conductor is a premise. -/
theorem laumonLadicTwistBijection_of_classMap
    (hSwan : TransportedLadicSwanStatement.{uK, uK, uV})
    (hF : ∀ (𝓀 : Type uK) [Field 𝓀] [Finite 𝓀] (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : 𝓀) ≠ 0 →
      let X := LaurentSeries 𝓀
      let : ValuativeRel X := LocalField.Laurent.valuativeRel 𝓀
      let Ω := SeparableClosure X
      let Γ := Ω ≃ₐ[X] Ω
      let f := MonoidHom.id Γ
      let C := IrreducibleLadicClassesByRank.{uK, uK, uV} X Ω ℓ
      let := ladicUnramifiedTwistAction.{uK, uK, uV} X Ω ℓ
      ∃ F : C → C, Function.Injective F ∧
        (∀ c : C, ∃ A B : FiniteRepresentation.{0, uK, uV} (PadicAlgCl ℓ) Γ,
          classOf A = ladicClassForget X Ω ℓ c.2 ∧
          classOf B = ladicClassForget X Ω ℓ (F c).2 ∧
          (B.rank : ℝ) = A.rank + ladicSwan f A ∧ ladicSwan f B = ladicSwan f A) ∧
        (∀ b : C, (∃ B : FiniteRepresentation.{0, uK, uV} (PadicAlgCl ℓ) Γ,
          classOf B = ladicClassForget X Ω ℓ b.2 ∧ slopeSupport f B ⊆ Set.Iio (1 : ℝ)) →
          ∃ a, F a = b) ∧
        ∀ (χ : ladicUnramifiedCharacters X Ω ℓ) (c : C), F (χ • c) = χ • F c) :
    LaumonLadicTwistBijectionStatement.{uK, uV} := by
  intro 𝓀 _ _ ℓ _ hℓ ι k s _
  let X := LaurentSeries 𝓀
  let : ValuativeRel X := LocalField.Laurent.valuativeRel 𝓀
  let Ω := SeparableClosure X
  have hℓX : (ℓ : 𝓀[X]) ≠ 0 := by
    intro h
    apply hℓ
    have h' := congrArg (LocalField.Laurent.residueEquiv 𝓀) h
    rwa [map_natCast, map_zero] at h'
  obtain ⟨F, hInj, hRankSwan, hSurj, hTwist⟩ := hF 𝓀 ℓ hℓ
  exact exists_ladicSwanRankShiftEquiv_of_twist X Ω ℓ hSwan
    hℓX ι (absolute_slopeSupport_eq_singleton X Ω ℓ hℓX ι) F hRankSwan hInj hSurj hTwist k s

end Langlands.Henniart.Laumon
