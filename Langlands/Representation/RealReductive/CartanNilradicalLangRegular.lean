import Langlands.Representation.RealReductive.CartanSubgroupRegular
import Langlands.Representation.RealReductive.CartanRootMultiplicity
import Langlands.Representation.RealReductive.ParabolicNilradicalLangHaar

/-! # The nilradical Lang map at regular elements of a θ-stable Cartan subgroup -/

noncomputable section

set_option autoImplicit false

open Function

namespace Langlands.RealReductive

open Langlands.LinearLieGroup Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace RealReductiveGroup

variable {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

/-- At an element `h` of a θ-stable Cartan subgroup with `ξ_α(h) ≠ 1` for every root `α` of a
positive system, every vector of `𝔤` fixed by `Ad(h)` lies in `𝔥`. -/
theorem mem_of_adjoint_eq_self_of_rootCharacter_ne_one (h𝔥 : R.IsThetaStableCartan 𝔥)
    {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)} (hΦ : R.IsCartanPositiveSystem 𝔥 Φ) (h : R.cartanSubgroup 𝔥)
    (hreg : ∀ α ∈ Φ, ((R.cartanRootCharacter 𝔥 α h : ℂˣ) : ℂ) ≠ 1) {X : R.lieAlgebra}
    (hX : R.adjoint ((h : R.zeroGroup) : G) X = X) : X ∈ 𝔥 := by
  have hroot : ∀ α : 𝔥 →ₗ[ℝ] ℂ, R.IsCartanRoot 𝔥 α → ∀ Z ∈ R.cartanRootSpace 𝔥 α, Z ≠ 0 →
      R.complexAdjoint ((h : R.zeroGroup) : G) Z ≠ Z := fun α hα Z hZ hZ0 =>
    complexAdjoint_ne_self_of_mem_cartanRootSpace (R.daggerLie_mem_of_isThetaStableCartan h𝔥)
      hΦ (fun β hβ => R.finrank_cartanRootSpace_eq_one h𝔥 hβ) h hreg hα hZ hZ0
  have heq := maxGenEigenspace_adjoint_eq_of_forall_ne h𝔥.1 h hroot
  have hmem : X ∈ Module.End.maxGenEigenspace
      (R.adjoint ((h : R.zeroGroup) : G)).toLinearMap 1 :=
    (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨1, by simp [hX]⟩
  rw [heq] at hmem
  exact hmem

end RealReductiveGroup

namespace ParabolicPair

variable {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- The Lang differential at a Levi conjugate: `Ad((l⁻¹ z l)⁻¹) - 1 = Ad(l)⁻¹ (Ad(z⁻¹) - 1) Ad(l)`
on the nilradical. -/
theorem nilradicalLangLinear_conj (l z : P.leviSubgroup) :
    P.nilradicalLangLinear (l⁻¹ * z * l) =
      ((P.nilradicalLeviAd l).symm : P.nilradical →ₗ[ℝ] P.nilradical) ∘ₗ
        P.nilradicalLangLinear z ∘ₗ
          (((P.nilradicalLeviAd l).symm).symm : P.nilradical →ₗ[ℝ] P.nilradical) := by
  apply LinearMap.ext
  intro X
  apply Subtype.ext
  have hsymm : ∀ Y : P.nilradical,
      (((P.nilradicalLeviAd l).symm Y : P.nilradical) : 𝔸) =
        unitConjugation (R.toUnits (l : G))⁻¹ (Y : 𝔸) := by
    intro Y
    have h1 := P.coe_nilradicalLeviAd l ((P.nilradicalLeviAd l).symm Y)
    rw [LinearEquiv.apply_symm_apply] at h1
    rw [h1, unitConjugation_apply, unitConjugation_apply]
    simp only [inv_inv, ← mul_assoc, Units.inv_mul, one_mul]
    rw [mul_assoc, Units.inv_mul, mul_one]
  simp only [nilradicalLangLinear, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_symm, map_sub,
    Submodule.coe_sub, hsymm, P.coe_nilradicalLeviAd, unitConjugation_apply]
  simp only [mul_inv_rev, inv_inv, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv,
    Units.val_mul, mul_assoc]
  simp only [← mul_assoc, Units.inv_mul, one_mul]
  simp only [mul_assoc, mul_one]

/-- The Lang Jacobian is invariant under Levi conjugation. -/
theorem nilradicalLangJacobian_conj (l z : P.leviSubgroup) :
    P.nilradicalLangJacobian (l⁻¹ * z * l) = P.nilradicalLangJacobian z := by
  rw [nilradicalLangJacobian, nilradicalLangJacobian, P.nilradicalLangLinear_conj,
    LinearMap.det_conj]

/-- Injectivity of the Lang differential is invariant under Levi conjugation. -/
theorem injective_nilradicalLangLinear_conj_iff (l z : P.leviSubgroup) :
    Injective (P.nilradicalLangLinear (l⁻¹ * z * l)) ↔ Injective (P.nilradicalLangLinear z) := by
  rw [P.nilradicalLangLinear_conj]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, LinearEquiv.symm_symm]
  rw [(P.nilradicalLeviAd l).symm.injective.of_comp_iff,
    Function.Injective.of_comp_iff' _ (P.nilradicalLeviAd l).bijective]

/-- The Lang Jacobian is positive when the Lang differential is injective. -/
theorem nilradicalLangJacobian_pos_of_injective (z : P.leviSubgroup)
    (hinj : Injective (P.nilradicalLangLinear z)) : 0 < P.nilradicalLangJacobian z := by
  rw [nilradicalLangJacobian, abs_pos]
  intro h0
  rw [LinearMap.det_eq_zero_iff_ker_ne_bot, LinearMap.ker_eq_bot.mpr hinj] at h0
  exact h0 rfl

variable {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

/-- The regular element of `P` lies in `𝔥` when the split component of `P` is `𝔥 ∩ 𝔭`. -/
theorem regularLie_mem_of_splitPart_eq
    (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype) :
    P.regularLie ∈ 𝔥 := by
  have hmem := P.regular_mem
  rw [hSplit] at hmem
  obtain ⟨X, hX, hXe⟩ := Submodule.mem_map.mp hmem
  have hXY : X = P.regularLie := Subtype.ext hXe
  rw [← hXY]
  exact hX.1

/-- **Injectivity of the Lang differential at regular elements of a θ-stable Cartan subgroup.**
If the split component of `P` is `𝔥 ∩ 𝔭` and `h ∈ H` has `ξ_α(h) ≠ 1` for every root of a
positive system, then `Ad(h) - 1` is injective on the nilradical. -/
theorem injective_nilradicalLangLinear_inv_of_rootCharacter_ne_one
    (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
    {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)} (hΦ : R.IsCartanPositiveSystem 𝔥 Φ) (h : R.cartanSubgroup 𝔥)
    (hreg : ∀ α ∈ Φ, ((R.cartanRootCharacter 𝔥 α h : ℂˣ) : ℂ) ≠ 1) (z : P.leviSubgroup)
    (hz : (z : G) = ((h : R.zeroGroup) : G)) :
    Injective (P.nilradicalLangLinear z⁻¹) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro X hX
  have hle : P.nilradical ≤ R.lieAlgebra.toSubmodule := by
    rw [P.nilradical_eq_lieAlgebra_inf_contractionSpace]
    exact inf_le_left
  let Y : R.lieAlgebra := ⟨X, hle X.property⟩
  have he : unitConjugation (R.toUnits (z : G)) (X : 𝔸) = X := by
    have h := sub_eq_zero.mp (show P.nilradicalLeviAd z⁻¹⁻¹ X - X = 0 from hX)
    rw [inv_inv] at h
    simpa only [P.coe_nilradicalLeviAd] using congrArg Subtype.val h
  have hY : R.adjoint ((h : R.zeroGroup) : G) Y = Y := by
    apply Subtype.ext
    rw [R.coe_adjoint_apply, ← hz]
    simpa only [unitConjugation_apply] using he
  have hY𝔥 : Y ∈ 𝔥 := RealReductiveGroup.mem_of_adjoint_eq_self_of_rootCharacter_ne_one h𝔥 hΦ h
    hreg hY
  have hH := P.regularLie_mem_of_splitPart_eq hSplit
  have hab : IsLieAbelian 𝔥 := R.isLieAbelian_of_isCartanSubalgebra h𝔥.1
  have hLie : ⁅P.regularLie, Y⁆ = 0 := by
    have h0 : ⁅(⟨P.regularLie, hH⟩ : 𝔥), (⟨Y, hY𝔥⟩ : 𝔥)⁆ = 0 := trivial_lie_zero _ _ _ _
    simpa using congrArg Subtype.val h0
  have hc : Commute P.regular (X : 𝔸) :=
    sub_eq_zero.mp (congrArg (fun Z : R.lieAlgebra => (Z : 𝔸)) hLie)
  have hcq : Commute (P.regularUnit : 𝔸) (X : 𝔸) := by
    rw [P.coe_regularUnit]
    exact hc.exp_left
  have hseq (m : ℕ) : unitConjugation (P.regularUnit ^ m)⁻¹ (X : 𝔸) = X := by
    apply unitConjugation_eq_self
    exact Commute.units_inv_left (by simpa only [Units.val_pow_eq_pow_val] using hcq.pow_left m)
  have ht := mem_contractionSpace.mp (P.nilradical_le_contractionSpace X.property)
  simp only [hseq] at ht
  exact Subtype.ext (tendsto_nhds_unique tendsto_const_nhds ht)

end ParabolicPair

end Langlands.RealReductive

end
