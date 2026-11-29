import Langlands.AlgebraicGeometry.Picard.OpenImmersionIdealLocalFreeness
import Langlands.AlgebraicGeometry.Picard.RelativeEffectiveDivisor
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! # Effective Cartier divisors and schematic closure -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard.StructureKernelModule

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.Picard

private theorem toImage_schemeTheoreticallyDominant {X Y : Scheme.{u}} (f : Y ⟶ X)
    [QuasiCompact f] : IsSchemeTheoreticallyDominant f.toImage := by
  refine ⟨Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun U : X.affineOpens ↦ ⟨f.imageι ⁻¹ᵁ U.1, U.2.preimage f.imageι⟩) ?_ ?_⟩
  · simp only [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top, Scheme.Hom.preimage_top]
  · intro U
    rw [f.toImage.ker_apply, Scheme.IdealSheafData.ideal_bot]
    exact (RingHom.injective_iff_ker_eq_bot _).mp (f.toImage_app_injective U)

private theorem app_eq_zero_congr {X Y : Scheme.{u}} {f g : Y ⟶ X} (e : f = g)
    (U : X.Opens) (c : Γ(X, U)) : f.app U c = 0 ↔ g.app U c = 0 := by
  subst g
  rfl

private theorem imageι_app_eq_zero_iff {X Y : Scheme.{u}} (f : Y ⟶ X) [QuasiCompact f]
    (U : X.Opens) (c : Γ(X, U)) : f.imageι.app U c = 0 ↔ f.app U c = 0 := by
  let : IsSchemeTheoreticallyDominant f.toImage := toImage_schemeTheoreticallyDominant f
  calc
    f.imageι.app U c = 0 ↔ (f.toImage ≫ f.imageι).app U c = 0 := by
      rw [Scheme.Hom.comp_app, CommRingCat.comp_apply]
      exact (map_eq_zero_iff _ (f.toImage.app_injective (f.imageι ⁻¹ᵁ U))).symm
    _ ↔ f.app U c = 0 := app_eq_zero_congr f.toImage_imageι U c

private theorem exists_kernelModuleι_app_eq {X Y : Scheme.{u}} (f : Y ⟶ X)
    (U : X.Opens) (c : Γ(X, U)) :
    (∃ m : Γ(kernelModule f, U), (kernelModuleι f).app U m = c) ↔ f.app U c = 0 := by
  constructor
  · rintro ⟨m, rfl⟩
    exact m.property
  · intro hc
    exact ⟨⟨c, hc⟩, rfl⟩

/-- The schematic closure of a Cartier divisor across an open immersion is Cartier
when the ambient scheme is locally Noetherian and the complementary stalks are factorial. -/
theorem IsEffectiveCartierIdeal.map_openImmersion {X Y : Scheme.{u}} [IsLocallyNoetherian X]
    {j : Y ⟶ X} [IsOpenImmersion j] [QuasiCompact j]
    (hUFD : ∀ x : X, x ∉ Set.range j → UniqueFactorizationMonoid (X.presheaf.stalk x))
    {I : Y.IdealSheafData} (hI : IsEffectiveCartierIdeal I) :
    IsEffectiveCartierIdeal (I.map j) := by
  let Z : EffectiveCartierDivisor Y := ⟨I, hI⟩
  let f := I.subschemeι ≫ j
  let : Mono (kernelModuleι f.imageι) := mono_of_isLimit_fork (kernelModuleIsKernel f.imageι)
  exact OpenImmersionIdeal.isLocallyFreeRankOne_of_range_iff j hUFD
    Z.idealLineBundle Z.idealInclusion (kernelModule f.imageι) (kernelModuleι f.imageι) fun U c ↦ by
    change (∃ m : Γ(kernelModule f.imageι, U), (kernelModuleι f.imageι).app U m = c) ↔
      ∃ m : Γ(kernelModule I.subschemeι, j ⁻¹ᵁ U),
        (kernelModuleι I.subschemeι).app (j ⁻¹ᵁ U) m = j.app U c
    rw [exists_kernelModuleι_app_eq, exists_kernelModuleι_app_eq, imageι_app_eq_zero_iff]
    rfl

end Langlands.AlgebraicGeometry.Picard
