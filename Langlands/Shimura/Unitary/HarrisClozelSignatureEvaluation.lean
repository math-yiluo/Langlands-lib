import Langlands.Shimura.Unitary.HarrisClozelComplexEvaluation
import Langlands.Shimura.Unitary.HarrisClozelComplexTransfer
import Langlands.Shimura.Unitary.HarrisClozelSpecializedSplitting
import Langlands.Shimura.Unitary.HarrisClozelRealCoordinates

/-! # The transferred splitting in the signature coordinates -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000

open CategoryTheory NumberField Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Shimura.ClozelRealPlace Langlands.JacquetLanglands
open scoped Classical TensorProduct CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

variable {F A : Type} [Field F] [NumberField F] [IsTotallyComplex F]
  [DivisionRing A] [Algebra F A] [FiniteDimensional F A] {r : ℕ}
local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "Chart" => (InfiniteAdeleRing F ⊗[F] A) ≃ₐ[InfiniteAdeleRing F]
  Matrix (Fin (r + 1)) (Fin (r + 1)) (InfiniteAdeleRing F)
local notation "tensorCoord" => FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A)
  (CommAlgCat.of F (InfiniteAdeleRing F))

private theorem complexTensorChart_infinite (φ : F →+* ℂ) (x : InfiniteAdelicGroupPoints F Gd) :
    letI : Algebra F ℂ := φ.toAlgebra
    let a := complexCompletionChart φ
    (complexTensorChart (NumberField.InfinitePlace.mk φ) a.val a.property.1 a.property.2
      (InfiniteAdelicGroupPoints.atPlace F Gd (NumberField.InfinitePlace.mk φ) x)).val =
        Algebra.TensorProduct.map (complexEvaluation φ) (AlgHom.id F A) (tensorCoord x).val := by
  let _ : Algebra F ℂ := φ.toAlgebra
  let f := CommAlgCat.ofHom (Pi.evalAlgHom F (fun v : NumberField.InfinitePlace F => v.Completion)
    (NumberField.InfinitePlace.mk φ))
  let b := CommAlgCat.ofHom (complexCompletionChart φ).val.toAlgHom
  change (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A) (CommAlgCat.of F ℂ)
    (((Gd).affinePointMap b).comp ((Gd).affinePointMap f) x)).val = _
  rw [← GroupScheme.affinePointMap_comp, GroupScheme.affinePointMap_apply,
    FiniteAlgebraUnits.affinePointsEquiv_naturality]
  rfl

variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E A]
  (D : CentralSimpleUnitaryData E F A (r + 1))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ)
  (hΦ : IsCMSection E F Φ)

/-- Decompose the infinite division group into complex factors via the signature charts. -/
def signatureInfiniteProduct : InfiniteAdelicGroupPoints F Gd ≃ₜ*
    ((E →+* ℝ) → ComplexGroup (r + 1)) := by
  let e := piReindexEquiv (X := InfinitePlaceGroupPoints F Gd) (signaturePlaces hΦ)
  let t := signaturePlaceChart D C
  exact ((InfiniteAdelicGroupPoints.completions F Gd).trans e).trans
    { toMulEquiv := MulEquiv.piCongrRight fun w => (t w).toMulEquiv
      continuous_toFun := continuous_pi fun w => (t w).continuous.comp (continuous_apply w)
      continuous_invFun := continuous_pi fun w => (t w).symm.continuous.comp (continuous_apply w) }

/-- At each embedding one fixed matrix conjugates the evaluated adelic splitting to
its signature chart. -/
theorem signatureInfiniteProduct_conj (s : Chart) (τ : E →+* ℝ) :
    ∃ U : (Matrix (Fin (r+1)) (Fin (r+1)) ℂ)ˣ, ∀ x : InfiniteAdelicGroupPoints F Gd,
      matrixOf (signatureInfiniteProduct D C hΦ x τ) =
        U.val * (s (tensorCoord x).val).map (complexEvaluation (Φ τ)) * (U⁻¹).val := by
  let _ : Algebra E ℝ := τ.toAlgebra
  let _ : Algebra F ℂ := (Φ τ).toAlgebra
  let a := complexCompletionChart (Φ τ)
  let u := FiniteUnitary.matrixChartOfCenterCompatible D.dimension
    (C.equiv τ).toAlgHom (C.equiv τ).surjective (C.center τ)
  obtain ⟨U, hU⟩ := exists_conj_specializedSplitting s (complexEvaluation (Φ τ)) u.val
  refine ⟨U, fun x => ?_⟩
  let v := NumberField.InfinitePlace.mk (Φ τ)
  change u.val (complexTensorChart v a.val a.property.1 a.property.2
    (InfiniteAdelicGroupPoints.atPlace F Gd v x)).val = _
  exact (congrArg u.val (complexTensorChart_infinite (Φ τ) x)).trans (hU _)

/-- The inclusion of one signature factor in the infinite division group. -/
def signatureInclusion (τ : E →+* ℝ) : ComplexGroup (r + 1) →* InfiniteAdelicGroupPoints F Gd :=
  (signatureInfiniteProduct D C hΦ).symm.toMonoidHom.comp
    (MonoidHom.mulSingle (fun _ : E →+* ℝ => ComplexGroup (r + 1)) τ)

/-- In the signature coordinates the oriented transferred inclusion is a single
factor inclusion up to conjugation inside that factor. -/
theorem divisionInfiniteInclusion_signature (s : Chart) (τ : E →+* ℝ) :
    ∃ u : ComplexGroup (r + 1), ∀ g : ComplexGroup (r + 1),
      divisionInfiniteInclusion s
        (complexPlaceCoordinate (complexPlaceOf (Φ τ)) (complexOrientationOf (Φ τ)) g) =
          ofInfinite F Gd (signatureInclusion D C hΦ τ (u * g * u⁻¹)) := by
  obtain ⟨U, hU⟩ := signatureInfiniteProduct_conj D C hΦ s τ
  let e := complexMatrixChart (r + 1)
  refine ⟨e.symm U, fun g => ?_⟩
  let M := complexPlaceCoordinate (complexPlaceOf (Φ τ)) (complexOrientationOf (Φ τ)) g
  let x : InfiniteAdelicGroupPoints F Gd := (tensorCoord).symm ((Units.mapEquiv s.toRingEquiv.toMulEquiv).symm M)
  have hx : s (tensorCoord x).val = M.val := by
    unfold x
    rw [MulEquiv.apply_symm_apply]
    exact s.apply_symm_apply _
  change ofInfinite F Gd x = _
  apply congrArg (ofInfinite F Gd)
  apply (signatureInfiniteProduct D C hΦ).injective
  change _ = signatureInfiniteProduct D C hΦ ((signatureInfiniteProduct D C hΦ).symm
    (Pi.mulSingle τ (e.symm U * g * (e.symm U)⁻¹)))
  rw [ContinuousMulEquiv.apply_symm_apply]
  funext w
  by_cases hw : w = τ
  · subst w
    rw [Pi.mulSingle_eq_same]
    apply e.injective
    rw [map_mul, map_mul, map_inv, ContinuousMulEquiv.apply_symm_apply]
    apply Units.ext
    change matrixOf (signatureInfiniteProduct D C hΦ x τ) = U.val * matrixOf g * (U⁻¹).val
    rw [hU, hx, complexEvaluation_coordinate]
  · have hne : complexPlaceOf (Φ w) ≠ complexPlaceOf (Φ τ) := fun he =>
      hw ((signaturePlaces hΦ).injective (congrArg Subtype.val he))
    obtain ⟨V, hV⟩ := signatureInfiniteProduct_conj D C hΦ s w
    rw [Pi.mulSingle_eq_of_ne hw]
    apply e.injective
    rw [map_one]
    apply Units.ext
    change matrixOf (signatureInfiniteProduct D C hΦ x w) = 1
    rw [hV, hx, complexEvaluation_coordinate_ne (Φ w) _ hne, mul_one, Units.mul_inv]

end Langlands.Shimura.HarrisClozel
