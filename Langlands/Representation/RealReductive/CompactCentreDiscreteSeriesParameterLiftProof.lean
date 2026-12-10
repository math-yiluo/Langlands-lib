import Langlands.Representation.RealReductive.CompactCentreDiscreteSeriesParameterLiftStatement

/-! # Lifting regular parameters across the compact central product -/

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
  {P : CompactCentreDerivedProduct R}

namespace CompactCentreDerivedProduct.CartanData

variable (C : P.CartanData 𝔱)

local notation "𝔷" => LieAlgebra.center ℝ R.lieAlgebra

/-- The extension of a shifted derived form is the shift of the extended form. -/
theorem extendCartanForm_sub_rho (ν : C.cartan →ₗ[ℝ] ℂ) (η : 𝔷 →ₗ[ℝ] ℂ) :
    C.extendCartanForm (ν - RealReductiveGroup.rho (P.derivedGroup.positiveRootsOfForm C.cartan ν)) η =
      C.extendCartanForm ν η -
        RealReductiveGroup.rho (R.positiveRootsOfForm 𝔱 (C.extendCartanForm ν η)) := by
  rw [C.positiveRootsOfForm_eq_image, C.extendCartanForm_comp_inclusion,
    rho_image_comp_of_surjective _ C.projection_leftInverse.surjective]
  ext X
  simp only [extendCartanForm, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply]
  ring

end CompactCentreDerivedProduct.CartanData

/-- Regularity is preserved by adding the differential on the central summand.
Agreement on the overlap gives the shifted character of the extended parameter. -/
theorem compactCentreDiscreteSeriesParameterLift :
    CompactCentreDiscreteSeriesParameterLiftStatement R := by
  intro hData P 𝔱 h𝔱 C _ _ ν hReg ξ hξ hξDiff χ hχ hAgree
  obtain ⟨η, hη⟩ := P.exists_centreCharacterDifferential χ hχ
  obtain ⟨ψ, hψ, hMul⟩ := C.exists_cartanCharacter_of_agreement ξ χ hξ hχ hAgree
  have hDiff := C.isCharacterDifferential_of_cartanCentreProduct hMul hξDiff hη
  rw [C.extendCartanForm_sub_rho] at hDiff
  let lam := C.extendCartanForm ν η
  have hLamReg : R.IsRegularParameter 𝔱 lam := by
    intro β hβ
    obtain ⟨α, rfl⟩ := C.roots_image β hβ
    have hα := (C.root_iff α).mp hβ
    rw [C.root_pairing lam α hα, show lam.comp C.inclusion = ν from C.extendCartanForm_comp_inclusion ν η]
    exact hReg α hα
  have hPos := (hData 𝔱 h𝔱).2.2.2.1 lam hLamReg
  exact ⟨η, hη, ⟨_, hPos, fun _ h => le_of_lt h.2, ψ, hψ, hDiff⟩, hLamReg, ψ, hψ, hDiff, hMul⟩

end Langlands.RealReductive
