import Langlands.Representation.Unramified.PairedHeckeScalars
import Langlands.Representation.Unramified.SphericalHeckeDetermination
import Langlands.Representation.Unramified.SphericalHeckeGenerationProof

/-! # Spherical averages of coefficients with a common Hecke spectrum -/

noncomputable section

namespace Langlands.Unramified.PairedHecke

open Correspondence MeasureTheory Hecke HarmonicAnalysis

universe uF uV uW

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) {r : ℕ}
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (GeneralLinear (r + 1) F.Carrier) V} (hρ : IsSmooth ρ)
  {σ : Representation ℂ (GeneralLinear (r + 1) F.Carrier) W} (hσ : IsSmooth σ)

local notation "K" => sphericalOpenSubgroup F r
local notation "μ" => sphericalHaar F r

/-- If the standard elements act by the same prescribed scalars, every element of the
spherical Hecke algebra acts by a common scalar on the two fixed spaces. -/
theorem exists_common_scalar_of_standard {s : Eigenvalues (r + 1)}
    (hρs : ∀ i x, corner F ρ hρ (standardHeckeElement F r i) x = standardHeckeScalar F s i • x)
    (hσs : ∀ i x, corner F σ hσ (standardHeckeElement F r i) x = standardHeckeScalar F s i • x)
    (f : SphericalHeckeAlgebra F r) :
    ∃ c : ℂ, corner F ρ hρ f = algebraMap ℂ _ c ∧ corner F σ hσ f = algebraMap ℂ _ c := by
  have hρ' i : corner F ρ hρ (standardHeckeElement F r i) =
      algebraMap ℂ _ (standardHeckeScalar F s i) := by
    apply LinearMap.ext
    intro x
    rw [Module.algebraMap_end_apply, hρs]
  have hσ' i : corner F σ hσ (standardHeckeElement F r i) =
      algebraMap ℂ _ (standardHeckeScalar F s i) := by
    apply LinearMap.ext
    intro x
    rw [Module.algebraMap_end_apply, hσs]
  let P := (corner F ρ hρ).prod (corner F σ hσ)
  have hle : Algebra.adjoin ℂ (Set.range (standardHeckeElement F r)) ≤
      (⊥ : Subalgebra ℂ _).comap P := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_comap, Algebra.mem_bot]
    refine ⟨standardHeckeScalar F s i, ?_⟩
    rw [Prod.algebraMap_apply, AlgHom.prod_apply, hρ', hσ']
  obtain ⟨m, hm⟩ := sphericalHeckeGeneration p F r f
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (hle hm)
  have hcρ := (congrArg Prod.fst hc).symm
  have hcσ := (congrArg Prod.snd hc).symm
  set t := standardHeckeScalar F s (Fin.last (r + 1))
  have ht : t ^ m ≠ 0 := pow_ne_zero _ (standardHeckeScalar_last_ne_zero F s)
  refine ⟨(t ^ m)⁻¹ * c, eq_algebraMap_inv_mul_of_algebraMap_mul _ ht ?_,
    eq_algebraMap_inv_mul_of_algebraMap_mul _ ht ?_⟩
  · change corner F ρ hρ (standardHeckeElement F r (Fin.last (r + 1)) ^ m * f) =
      algebraMap ℂ _ c at hcρ
    rwa [map_mul, map_pow, hρ', ← map_pow] at hcρ
  · change corner F σ hσ (standardHeckeElement F r (Fin.last (r + 1)) ^ m * f) =
      algebraMap ℂ _ c at hcσ
    rwa [map_mul, map_pow, hσ', ← map_pow] at hcσ

/-- Applying any algebraic linear functional to a spherical projection computes the
scalar average over the volume-one spherical subgroup. -/
theorem functional_sphericalProjection (x : V) (L : V →ₗ[ℂ] ℂ) :
    L (sphericalProjection F ρ hρ x : V) = ∫ k in (K : Set _), L (ρ k x) ∂μ := by
  rw [fixedProjection_apply, heckeAction_apply, integratedAction_dual,
    ← integral_indicator (K).isOpen.measurableSet]
  congr 1
  funext k
  change HeckeAlgebra.normalizedIndicator μ K (sphericalOpenSubgroup_isCompact F r) k *
    L (ρ k x) = (K : Set _).indicator (fun k => L (ρ k x)) k
  by_cases hk : k ∈ K <;>
    simp [HeckeAlgebra.normalizedIndicator_apply, hk]

/-- The left translate of the normalized indicator, projected to the spherical corner. -/
def translatedIndicatorCorner (g : GeneralLinear (r + 1) F.Carrier) :
    SphericalHeckeAlgebra F r :=
  HeckeAlgebra.Corner.project μ K (sphericalOpenSubgroup_isCompact F r)
    ((HeckeAlgebra.toTestFunction μ).symm (TestFunction.leftTranslate g
      (HeckeAlgebra.toTestFunction μ
        (HeckeAlgebra.normalizedIndicator μ K (sphericalOpenSubgroup_isCompact F r)))))

private theorem corner_translatedIndicator (g : GeneralLinear (r + 1) F.Carrier)
    (x : fixedVectors ρ (K).toSubgroup) :
    corner F ρ hρ (translatedIndicatorCorner F g) x = sphericalProjection F ρ hρ (ρ g x) := by
  rw [translatedIndicatorCorner, cornerAction_project, heckeAction_apply,
    LinearEquiv.apply_symm_apply, integratedAction_leftTranslate, ← heckeAction_apply,
    heckeAction_normalizedIndicator_of_fixed μ ρ hρ K (sphericalOpenSubgroup_isCompact F r)
      x.property]

/-- Two smooth representations with the same standard spherical Hecke scalars have
proportional compact averages of fixed-vector coefficients. The coefficient on the second
representation is normalized by its value at the identity. -/
theorem integral_translate_eq_mul_of_standard {s : Eigenvalues (r + 1)}
    (hρs : ∀ i x, corner F ρ hρ (standardHeckeElement F r i) x = standardHeckeScalar F s i • x)
    (hσs : ∀ i x, corner F σ hσ (standardHeckeElement F r i) x = standardHeckeScalar F s i • x)
    (x : fixedVectors ρ (K).toSubgroup) (y : fixedVectors σ (K).toSubgroup)
    (L : V →ₗ[ℂ] ℂ) (M : W →ₗ[ℂ] ℂ) (hy : M y = 1) (g : GeneralLinear (r + 1) F.Carrier) :
    (∫ k in (K : Set _), L (ρ (k * g) x) ∂μ) =
      (∫ k in (K : Set _), M (σ (k * g) y) ∂μ) * L x := by
  obtain ⟨c, hA, hB⟩ := exists_common_scalar_of_standard F hρ hσ hρs hσs
    (translatedIndicatorCorner F g)
  simp_rw [map_mul, Module.End.mul_apply]
  rw [← functional_sphericalProjection F hρ, ← functional_sphericalProjection F hσ,
    ← corner_translatedIndicator F hρ, ← corner_translatedIndicator F hσ, hA, hB,
    Module.algebraMap_end_apply, Module.algebraMap_end_apply, Submodule.coe_smul,
    Submodule.coe_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hy, mul_one]

end Langlands.Unramified.PairedHecke
