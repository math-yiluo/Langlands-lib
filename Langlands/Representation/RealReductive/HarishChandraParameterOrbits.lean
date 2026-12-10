import Langlands.Algebra.HarishChandra.HarishChandraIsomorphismStatement
import Langlands.Algebra.HarishChandra.InvariantEvaluationStatement
import Langlands.Algebra.HarishChandra.ParabolicIndependence
import Langlands.Representation.RealReductive.InducedInfinitesimalCharacterStatement

/-! # Harish-Chandra parameters and Weyl orbits -/

noncomputable section

namespace Langlands.RealReductive

open Langlands.Algebra
open Langlands.Algebra.HarishChandra

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {H : LieSubalgebra ℂ L}

local notation "Z" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)

private def characterAt (hc : Z ≃ₐ[ℂ] reflectionInvariantSubalgebra H)
    (Λ : H →ₗ[ℂ] ℂ) : Z →ₐ[ℂ] ℂ :=
  (SymmetricAlgebra.lift Λ).comp ((reflectionInvariantSubalgebra H).val.comp hc.toAlgHom)

/-- Evaluating the Harish-Chandra isomorphism gives the unique character with
the prescribed parameter. Equality of these characters is Weyl conjugacy. -/
theorem harishChandraParameter_orbits
    (harishChandraIso : HarishChandraIsomorphismStatement.{u})
    (hEval : InvariantEvaluationStatement.{0, u, u}) (hH : IsSplitCartan H)
    [Finite (absoluteWeylGroup H)] :
    (∀ Λ : H →ₗ[ℂ] ℂ, ∃! χ, IsHarishChandraParameter H Λ χ) ∧
      ∀ Λ Λ' : H →ₗ[ℂ] ℂ,
        (∃ χ, IsHarishChandraParameter H Λ χ ∧ IsHarishChandraParameter H Λ' χ) ↔
          ∃ s : absoluteWeylGroup H, s.1 Λ = Λ' := by
  obtain ⟨hc, hcongr⟩ := harishChandraIso L H hH
  obtain ⟨B₀⟩ := hH.nonempty_weightBasis
  obtain ⟨X₀, hX₀⟩ := B₀.exists_regular_levi 0
  have hreg : IsRealRegular H X₀ :=
    (B₀.isRealRegular_iff X₀).mpr fun a ha => hX₀ a ha (map_zero _)
  have hchar (Λ : H →ₗ[ℂ] ℂ) (χ : Z →ₐ[ℂ] ℂ) :
      IsHarishChandraParameter H Λ χ ↔ χ = characterAt hc Λ := by
    constructor
    · rintro ⟨B, X, hX, h⟩
      exact AlgHom.ext fun z => eq_of_sub_mem_vermaIdeal hH hX _ _ (h z) (hcongr B X hX Λ z)
    · rintro rfl
      exact ⟨B₀, X₀, hreg, hcongr B₀ X₀ hreg Λ⟩
  refine ⟨fun Λ => ⟨characterAt hc Λ, (hchar Λ _).mpr rfl, fun χ => (hchar Λ χ).mp⟩, ?_⟩
  intro Λ Λ'
  constructor
  · rintro ⟨χ, hχ, hχ'⟩
    have he : characterAt hc Λ = characterAt hc Λ' :=
      ((hchar Λ χ).mp hχ).symm.trans ((hchar Λ' χ).mp hχ')
    apply (hEval ℂ H (absoluteWeylGroup H) (absoluteWeylGroup H).subtype Λ Λ').mp
    intro q hq
    let q' : reflectionInvariantSubalgebra H := ⟨q, hq⟩
    have hz := DFunLike.congr_fun he (hc.symm q')
    change SymmetricAlgebra.lift Λ (hc (hc.symm q') : SymmetricAlgebra ℂ H) =
      SymmetricAlgebra.lift Λ' (hc (hc.symm q') : SymmetricAlgebra ℂ H) at hz
    rwa [hc.apply_symm_apply] at hz
  · rintro ⟨s, rfl⟩
    refine ⟨characterAt hc Λ, (hchar Λ _).mpr rfl, (hchar _ _).mpr ?_⟩
    exact AlgHom.ext fun z => ((hc z).property s Λ).symm

end Langlands.RealReductive
