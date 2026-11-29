import Langlands.Global.AdelicParameterTwistCenterFiniteReduction
import Langlands.Global.AdelicNormOneTangentFlow
import Langlands.Global.AdelicSmoothVectorParametrixProof
import Langlands.Geometry.Manifold.SmoothGroupHomLie

/-! # The differential of an adelic parameter character -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions
  Langlands.Geometry.Manifold AdelicGroupPoints InfiniteAdelicGroupPoints

variable {F : Type u} [Field F] [NumberField F]
  {M P : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left] [IsAffine P.X.left]
  {d : ℕ} (hsmooth : SmoothOfRelativeDimension d M.X.hom)

/-- On an actual smooth one-parameter subgroup, the identity differential of the
parameter character is evaluation of the parameter at the logarithm of the point at time one. -/
theorem plotSmoothCharacterDifferential_leviParameterCharacter_curve (l : M ⟶ P) :
    let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    let := smoothChartedSpace F M hsmooth
    ∀ (c : ℝ → InfiniteAdelicGroupPoints F M),
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, smoothModel F d) ∞ c → c 0 = 1 →
      (∀ s t, c (s + t) = c s * c t) →
      ∀ (lam : ComplexCharacterParameter F P) (w : ℂ),
        plotSmoothCharacterDifferential F M hsmooth (leviParameterCharacter F l lam)
          (w ⊗ₜ[ℝ] (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, smoothModel F d) c 0 (1 : ℝ))) =
        w * complexParameterPairing F P lam
          (characterLog F P (map F M P l (ofInfinite F M (c 1)))) := by
  intro _ _ c hc hc0 hcAdd lam w
  let := smoothLieGroup F M hsmooth
  let I := 𝓘(ℝ, smoothModel F d)
  let χ := leviParameterCharacter F l lam
  let H (t : ℝ) := characterLog F P (map F M P l (ofInfinite F M (c t)))
  have hH (t : ℝ) : H t = t • H 1 := by
    simp only [H, characterLog_map, ← map_smul]
    apply congrArg (realCharacterDualMap F M P l)
    apply AddMonoidHom.ext
    intro ψ
    change characterLog F M (ofInfinite F M (c t)) ψ =
      t * characterLog F M (ofInfinite F M (c 1)) ψ
    rw [characterLog_of_smoothOneParameter F M hsmooth c hc hc0 hcAdd t,
      characterLog_of_smoothOneParameter F M hsmooth c hc hc0 hcAdd 1, one_mul]
  let v := complexParameterPairing F P lam (H 1)
  have he : χ ∘ c = fun t : ℝ => Complex.exp ((t : ℂ) * v) := by
    funext t
    change Complex.exp (complexParameterPairing F P lam (H t)) = _
    rw [hH t, map_smul, Complex.real_smul]
  have hχ : ContMDiff I 𝓘(ℝ, ℂ) ∞ χ :=
    (isPlotSmooth_iff_contMDiff F M hsmooth χ).mp
      (parameterPower_map_ofInfinite_mem_infinitePlotSmoothFunctions l lam)
  have hd : HasDerivAt (χ ∘ c) v 0 := by
    rw [he]
    have h := (Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))).hasDerivAt.mul_const v
    simpa using h.cexp
  have hcomp := mvfderiv_comp_apply_of_eq (I := I) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ)
    (hχ.mdifferentiableAt (x := 1) (by simp)) (hc.mdifferentiableAt (by simp)) hc0 (1 : ℝ)
  rw [mvfderiv_eq_fderiv, hd.hasFDerivAt.fderiv] at hcomp
  change (1 : ℝ) • v = mvfderiv I χ 1 (mfderiv 𝓘(ℝ, ℝ) I c 0 (1 : ℝ)) at hcomp
  rw [one_smul] at hcomp
  rw [plotSmoothCharacterDifferential_tmul, groupDirectionalValue_one, ← hcomp]

/-- The identity differential of the actual Levi parameter character depends complex
linearly on the spectral parameter. -/
def AdelicParameterCharacterDifferentialStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (M P : GroupScheme (Spec (CommRingCat.of F))) [IsAffine M.X.left] [IsAffine P.X.left],
    IsConnectedReductive M → ∀ {d : ℕ} (hsmooth : SmoothOfRelativeDimension d M.X.hom)
    (l : M ⟶ P),
    ∃ differential : ComplexCharacterParameter F P →ₗ[ℂ]
        (AdelicComplexLieAlgebra F M hsmooth →ₗ[ℂ] ℂ),
      ∀ lam, differential lam =
        plotSmoothCharacterDifferential F M hsmooth (leviParameterCharacter F l lam)

theorem adelicParameterCharacterDifferential : AdelicParameterCharacterDifferentialStatement.{u} := by
  classical
  intro F _ _ M P _ _ hM d hsmooth l
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F M hsmooth
  let I := 𝓘(ℝ, smoothModel F d)
  let V := GroupLieAlgebra I (InfiniteAdelicGroupPoints F M)
  let f (lam : ComplexCharacterParameter F P) :=
    plotSmoothCharacterDifferential F M hsmooth (leviParameterCharacter F l lam)
  obtain ⟨N, ρ, hρ⟩ := exists_isClosedLinearRealization_of_smooth F M hM hsmooth
  have hgen (w : ℂ) (X : V) :
      ∃ H : RealCharacterDual F P, ∀ lam, f lam (w ⊗ₜ[ℝ] X) =
        w * complexParameterPairing F P lam H := by
    obtain ⟨c, hc, hc0, hcAdd, hcX⟩ := Langlands.LinearLieGroup.exists_smoothOneParameter
      (A := ArchimedeanMatrix F N) hρ X
    refine ⟨characterLog F P (map F M P l (ofInfinite F M (c 1))), fun lam => ?_⟩
    calc
      f lam (w ⊗ₜ[ℝ] X) = f lam (w ⊗ₜ[ℝ] (mfderiv 𝓘(ℝ, ℝ) I c 0 (1 : ℝ))) := by
        rw [hcX]
      _ = _ := plotSmoothCharacterDifferential_leviParameterCharacter_curve hsmooth l
        c hc hc0 hcAdd lam w
  refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
  · intro lam eta
    apply LinearMap.ext
    intro X
    change f (lam + eta) X = f lam X + f eta X
    induction X using TensorProduct.inductionOn with
    | tmul w X =>
      obtain ⟨H, hH⟩ := hgen w X
      simp only [hH, map_add, LinearMap.add_apply, mul_add]
    | add X Y hX hY =>
      simp only [map_add, hX, hY]
      abel
  · intro w lam
    apply LinearMap.ext
    intro X
    change f (w • lam) X = w * f lam X
    induction X using TensorProduct.inductionOn with
    | tmul v X =>
      obtain ⟨H, hH⟩ := hgen v X
      simp only [hH, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    | add X Y hX hY =>
      simp only [map_add, hX, hY, mul_add]

end Langlands.Global
