import Langlands.AbelianScheme.ArtinianDeRhamInversionH1
import Langlands.Cohomology.ModuleComplex.TensorInvolutionHomology

/-! # The two negative inversion signs in degree-two tensor cohomology -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry HomologicalComplex
open scoped CategoryTheory.MonObj
open Langlands.Algebra Langlands.Cohomology.ModuleComplex
open Langlands.AlgebraicGeometry.AffineCechDeRham

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 1024

namespace Langlands.AbelianScheme

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]
  (A B : AbelianScheme (Spec (CommRingCat.of R)))
  (U : Scheme.AffineOpenCover.{u} A.X.left) (V : Scheme.AffineOpenCover.{u} B.X.left)
  [Finite U.I₀] [Finite V.I₀]
  (α : U.I₀ → U.I₀) (hα : ∀ i, coverOpens U i ≤ ι[A.X].left ⁻¹ᵁ coverOpens U (α i))
  (β : V.I₀ → V.I₀) (hβ : ∀ i, coverOpens V i ≤ ι[B.X].left ⁻¹ᵁ coverOpens V (β i))
  (ha : Function.Involutive α) (hb : Function.Involutive β)

/-- The tensor of the two explicit first de Rham modules identifies with
the degree-two cohomology classes of the total tensor on which each factor
inversion acts by `-1`. -/
def deRhamH1TensorIso_negativeInversions :
    (ModuleCat.of R (H1 A.X.hom U) ⊗ ModuleCat.of R (H1 B.X.hom V)) ≅
      ModuleCat.of R (tensorHomologyInvolutionPart
        (deRhamInversion A U α hα) (deRhamInversion B V β hβ) (-1) 2) := by
  let iA := oddDeRhamH1Iso A U α hα ha ≪≫ exteriorCechTotalH1Iso A.X.hom U
  let iB := oddDeRhamH1Iso B V β hβ hb ≪≫ exteriorCechTotalH1Iso B.X.hom V
  let rA := Classical.choice (nonempty_oddDeRhamCochain_reduction A U α hα ha)
  let rB := Classical.choice (nonempty_oddDeRhamCochain_reduction B V β hβ hb)
  exact (iA.symm ⊗ᵢ iB.symm) ≪≫ lowDegreeTensorCohomologyIso _ _ rA rB ≪≫
    (tensorInvolutionHomologyEquiv
      (deRhamInversion A U α hα) (deRhamInversion B V β hβ)
      (deRhamInversion_sq A U α hα ha) (deRhamInversion_sq B V β hβ hb)
      (-1) (half R) (by simp) (half_add_half R) 2).toModuleIso

set_option maxHeartbeats 800000 in
/-- On a pure tensor, the isomorphism gives the class of the tensor of two
total one-cycles representing the two factors. -/
theorem deRhamH1TensorIso_negativeInversions_tmul (x : H1 A.X.hom U) (y : H1 B.X.hom V) :
    ∃ (X : cocycles A.X.hom U) (Y : cocycles B.X.hom V),
      (boundaries A.X.hom U).mkQ X = x ∧ (boundaries B.X.hom V).mkQ Y = y ∧
      ((deRhamH1TensorIso_negativeInversions A B U V α hα β hβ ha hb).hom (x ⊗ₜ[R] y)).val =
        (tensorCochain (exteriorCechTotal A.X.hom U) (exteriorCechTotal B.X.hom V)).homologyπ 2
          (tensorDegreeOneCycles _ _ ((exteriorCechTotalCyclesOneIso A.X.hom U).inv X ⊗ₜ[R]
            (exteriorCechTotalCyclesOneIso B.X.hom V).inv Y)) := by
  let rA := Classical.choice (nonempty_oddDeRhamCochain_reduction A U α hα ha)
  let rB := Classical.choice (nonempty_oddDeRhamCochain_reduction B V β hβ hb)
  let jA := involutionCochainInclusion (deRhamInversion A U α hα) (-1 : R)
  let jB := involutionCochainInclusion (deRhamInversion B V β hβ) (-1 : R)
  obtain ⟨zx, hzx⟩ := (ModuleCat.epi_iff_surjective
    ((oddDeRhamCochain A U α hα).homologyπ 1)).1 inferInstance
      ((oddDeRhamH1Iso A U α hα ha).inv ((exteriorCechTotalH1Iso A.X.hom U).inv x))
  obtain ⟨zy, hzy⟩ := (ModuleCat.epi_iff_surjective
    ((oddDeRhamCochain B V β hβ).homologyπ 1)).1 inferInstance
      ((oddDeRhamH1Iso B V β hβ hb).inv ((exteriorCechTotalH1Iso B.X.hom V).inv y))
  have nat : ∀ {K L : CochainComplex (ModuleCat.{u} R) ℕ} (φ : K ⟶ L) (n : ℕ) (z : K.cycles n),
      homologyMap φ n (K.homologyπ n z) = L.homologyπ n (cyclesMap φ n z) := fun φ n z => by
    have h := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality φ n) z
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
    exact h
  refine ⟨(exteriorCechTotalCyclesOneIso A.X.hom U).hom (cyclesMap jA 1 zx),
    (exteriorCechTotalCyclesOneIso B.X.hom V).hom (cyclesMap jB 1 zy), ?_, ?_, ?_⟩
  · rw [← exteriorCechTotalH1Iso_homologyπ, ← nat, ← oddDeRhamH1Iso_hom_apply A U α hα ha, hzx,
      Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
  · rw [← exteriorCechTotalH1Iso_homologyπ, ← nat, ← oddDeRhamH1Iso_hom_apply B V β hβ hb, hzy,
      Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
  · rw [Iso.hom_inv_id_apply, Iso.hom_inv_id_apply]
    have e : ((deRhamH1TensorIso_negativeInversions A B U V α hα β hβ ha hb).hom
        (x ⊗ₜ[R] y)).val = homologyMap (tensorInvolutionInclusion (deRhamInversion A U α hα)
          (deRhamInversion B V β hβ) (-1)) 2
          ((lowDegreeTensorCohomologyIso _ _ rA rB).hom
            ((oddDeRhamH1Iso A U α hα ha).inv ((exteriorCechTotalH1Iso A.X.hom U).inv x) ⊗ₜ[R]
              (oddDeRhamH1Iso B V β hβ hb).inv ((exteriorCechTotalH1Iso B.X.hom V).inv y))) :=
      rfl
    have hl := ConcreteCategory.congr_hom (lowDegreeTensorCohomologyIso_homologyπ _ _ rA rB)
      (zx ⊗ₜ[R] zy)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul, hzx, hzy] at hl
    rw [e, hl, nat]
    exact congrArg _ (tensorDegreeOneCycles_cyclesMap jA jB zx zy)

end Langlands.AbelianScheme
