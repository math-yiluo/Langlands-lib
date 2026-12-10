import Langlands.Representation.Archimedean.HermitianCentreDecomposition
import Langlands.Representation.Archimedean.DolbeaultVanishing
import Langlands.Representation.Archimedean.DolbeaultInfinitesimalCharacterStatement

/-!
# The scalar of the `𝔨`-part on the `𝔭⁻`-invariants and the vanishing of the index

This file proves `DolbeaultInfinitesimalCharacterStatement`. See
`DolbeaultInfinitesimalCharacter.md`.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe uK uL uV uE uF

namespace HermitianGrading

variable {K : Type uK} [Group K] {L : Type uL} [LieRing L] [LieAlgebra ℂ L]
  {P : HarishChandraPair K L} (G : HermitianGrading P)
  {F : Type uF} [AddCommGroup F] [Module ℂ F] (πF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
  {E : Type uE} [AddCommGroup E] [Module ℂ E] (σ : P.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ E)
  (j : E →ₗ[ℂ] F)

/-- A map `j : E → F` intertwining `𝔨` intertwines `U(𝔨)`, acting on `F` through `U(𝔤)`. -/
theorem apply_lift_envelopingKInclusion (hjσ : ∀ (X : P.kAlgebra) (e : E), j (σ X e) = πF (X : L) (j e))
    (u : UniversalEnvelopingAlgebra ℂ P.kAlgebra) (e : E) :
    j (UniversalEnvelopingAlgebra.lift ℂ σ u e) =
      UniversalEnvelopingAlgebra.lift ℂ πF (P.envelopingKInclusion u) (j e) := by
  induction u using InfinitesimalCharacter.envInduction generalizing e with
  | algebraMap c =>
    simp only [AlgHom.commutes, Module.algebraMap_end_apply, map_smul]
  | ι x =>
    rw [HarishChandraPair.envelopingKInclusion_ι, UniversalEnvelopingAlgebra.lift_ι_apply,
      UniversalEnvelopingAlgebra.lift_ι_apply, hjσ]
  | mul a b ha hb =>
    rw [map_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ha, hb]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]

/-- `U(𝔤) 𝔭⁻` acts by zero on `j(E)` when `𝔭⁻` does. -/
theorem lift_apply_eq_zero_of_mem_minusLeftIdeal (hann : ∀ Y ∈ G.minus, ∀ e : E, πF Y (j e) = 0)
    {x : UniversalEnvelopingAlgebra ℂ L} (hx : x ∈ G.minusLeftIdeal) (e : E) :
    UniversalEnvelopingAlgebra.lift ℂ πF x (j e) = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Y, hY, rfl⟩ := hx
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    exact hann Y hY e
  | zero => rw [map_zero, LinearMap.zero_apply]
  | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
  | smul v x _ hx => rw [smul_eq_mul, map_mul, Module.End.mul_apply, hx, map_zero]

/-- The scalar by which `z` acts on `F` is the scalar by which a `𝔨`-part of `z` acts on `E`. -/
theorem lift_eq_smul_of_sub_mem (hj : Function.Injective j)
    (hjσ : ∀ (X : P.kAlgebra) (e : E), j (σ X e) = πF (X : L) (j e))
    (hann : ∀ Y ∈ G.minus, ∀ e : E, πF Y (j e) = 0)
    (z : UniversalEnvelopingAlgebra ℂ L) (u : UniversalEnvelopingAlgebra ℂ P.kAlgebra) (χ : ℂ)
    (hz : UniversalEnvelopingAlgebra.lift ℂ πF z = χ • 1)
    (hzu : z - P.envelopingKInclusion u ∈ G.minusLeftIdeal) :
    UniversalEnvelopingAlgebra.lift ℂ σ u = χ • 1 := by
  refine LinearMap.ext fun e => hj ?_
  have h := G.lift_apply_eq_zero_of_mem_minusLeftIdeal πF j hann hzu e
  rw [map_sub, LinearMap.sub_apply, hz, sub_eq_zero] at h
  rw [apply_lift_envelopingKInclusion πF σ j hjσ, ← h, LinearMap.smul_apply, LinearMap.smul_apply,
    Module.End.one_apply, Module.End.one_apply, map_smul]

end HermitianGrading

open HermitianGrading in
/-- `DolbeaultInfinitesimalCharacterStatement` follows from `DolbeaultVanishingStatement`. -/
theorem dolbeaultInfinitesimalCharacter_of_vanishing
    (h5 : DolbeaultVanishingStatement.{uK, uL, uV, uE}) :
    DolbeaultInfinitesimalCharacterStatement.{uK, uL, uV, uE, uF} := by
  intro K _ L _ _ _ P G F _ _ πF E _ _ σK σ j hj hjσ hann
  refine ⟨fun z u χ hz hzu => G.lift_eq_smul_of_sub_mem πF σ j hj hjσ hann z u χ hz hzu, ?_⟩
  intro hσK z χ hz hAd hχ V _ _ ρ π hcov hbij
  obtain ⟨u, hu⟩ := G.exists_isCentreKPart hz hAd
  exact h5 G σK σ hσK z u χ hz hAd hu
    (G.lift_eq_smul_of_sub_mem πF σ j hj hjσ hann z u χ hχ hu.2.2) ρ π hcov hbij

/-- **The infinitesimal character of `V` and the scalar of the `𝔨`-part on the `𝔭⁻`-invariants**:
`DolbeaultInfinitesimalCharacterStatement`. -/
theorem dolbeaultInfinitesimalCharacter :
    DolbeaultInfinitesimalCharacterStatement.{uK, uL, uV, uE, uF} :=
  dolbeaultInfinitesimalCharacter_of_vanishing dolbeaultVanishing

end Langlands.Archimedean
