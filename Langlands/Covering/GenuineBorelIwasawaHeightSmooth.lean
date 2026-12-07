import Langlands.Covering.GenuineBorelIwasawaHeight
import Langlands.Global.AdelicBlockEisensteinSmoothHeight
import Langlands.Global.AdelicBlockParabolicCharacters
import Langlands.Global.AdelicBlockScalarSections
import Langlands.Automorphic.GroupSchemeManifoldSmooth
import Langlands.GroupScheme.GeneralLinearSmoothFunctions
import Langlands.GroupScheme.GeneralLinearRelativeDimension

/-!
# Smoothness of the Borel Iwasawa height on archimedean slices

The logarithms `log ‖tᵢ‖` of the Iwasawa diagonal norms `iwasawaNorm` of `g ∈ GL_r(𝔸_K)` are the
Iwasawa height of the group scheme `GL_r` for its upper triangular (singleton block) parabolic,
paired with the diagonal entry characters. That height has smooth pairings on archimedean slices,
so `x ↦ log ‖tᵢ(x, b)‖` is a smooth function on the archimedean group for every finite adelic
point `b`, and so is every smooth function of the increments `log ‖tᵢ(g a)‖ - log ‖tᵢ(g)‖`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory AlgebraicGeometry NumberField TensorProduct
open scoped Classical CategoryTheory.MonObj NNReal ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.Covering.GenuineAutomorphic

open Langlands.GeneralLinear Langlands.Global
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open AdelicBlockEisensteinGeometry AdelicGroupPoints GeneralLinearGroupPoints
open AdelicBlockParabolic AdelicBlockDeterminantCharacter PrimitiveAdelicHeight

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

local notation "B₁" => BlockShape.singletons r
local notation "GLG" => groupScheme (Fin r) (CommRingCat.of K)

local instance heightSmoothGLAffine : IsAffine (GLG).X.left :=
  isAffine_groupScheme (Fin r) (CommRingCat.of K)

local instance heightSmoothParabolicAffine :
    IsAffine (blockParabolicScheme (Fin r) (CommRingCat.of K) (blockShapeWeight B₁)).X.left :=
  blockParabolic_isAffine K B₁

local instance heightSmoothParabolicClosed :
    IsClosedImmersion (blockParabolicHom (Fin r) (CommRingCat.of K)
      (blockShapeWeight B₁)).hom.hom.left :=
  isClosedSubgroup_blockParabolicHom (Fin r) (CommRingCat.of K) (blockShapeWeight B₁)

/-- For an upper triangular adelic matrix, the determinant norm of the `j`-th singleton block is
the idele norm of the `j`-th diagonal entry. -/
theorem blockDeterminantNorm_singletons (q : Full K B₁)
    (hq : q.val ∈ upperTriangularSubgroup r (Adeles K)) (j : Fin r) :
    blockDeterminantNorm K B₁ j (BlockShape.leviProjection B₁ (AdeleRing (𝓞 K) K) q) =
      upperTriangularNorm K r j ⟨q.val, hq⟩ := by
  change IdeleAbsoluteValue.full K _ = IdeleAbsoluteValue.full K _
  congr 1
  apply Units.ext
  change Matrix.det _ = _
  rw [Matrix.det_unique]
  have hidx : ∀ a, (BlockShape.singletons r).index j a = j :=
    fun a => BlockShape.singletons_index j a
  simp only [BlockShape.leviProjection_apply, hidx]
  rfl

/-- The Iwasawa height of the group scheme `GL_r` for the upper triangular parabolic, paired with
the `j`-th diagonal character, is `log ‖tⱼ‖` for the Iwasawa diagonal `t`. -/
theorem height_parabolicBlockCharacter_singletons (g : AdelicGroupPoints K GLG) (j : Fin r) :
    (isIwasawaCompact_blockParabolic K B₁).height g
        (parabolicBlockCharacter B₁ (CommRingCat.of K) j) =
      Real.log (((iwasawaNorm K r j (adelicHomeomorph K r g) : ℝ≥0ˣ) : ℝ≥0) : ℝ) := by
  set hK := isIwasawaCompact_blockParabolic K B₁
  obtain ⟨q, k, hqk⟩ := AdelicBlockScalarSections.exists_parabolic_mul_standardCompact K B₁
    (adelicHomeomorph K r g)
  let S := CommAlgCat.of K (AdeleRing (𝓞 K) K)
  let y := (blockParabolicPointsEquiv K B₁ S).symm q
  have hy : adelicHomeomorph K r
      (map K _ _ (blockParabolicHom (Fin r) (CommRingCat.of K) (blockShapeWeight B₁)) y) =
        q.val := by
    change affinePointsEquiv (Fin r) (CommRingCat.of K) S
      ((blockParabolicScheme (Fin r) (CommRingCat.of K) (blockShapeWeight B₁)).affinePointsTarget
        (blockParabolicHom (Fin r) (CommRingCat.of K) (blockShapeWeight B₁)) S y) = q.val
    rw [← blockParabolicPointsEquiv_val, MulEquiv.apply_symm_apply]
  let z := (adelicHomeomorph K r).symm k.val
  have hz : z ∈ standardCompactPoints K r := by
    change (adelicHomeomorph K r) z ∈ standardCompact K r
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact k.property
  have hg : map K _ _ (blockParabolicHom (Fin r) (CommRingCat.of K) (blockShapeWeight B₁)) y *
      z = g := by
    apply (adelicHomeomorph K r).injective
    rw [map_mul, hy, ContinuousMulEquiv.apply_symm_apply, hqk]
  have hyq : blockParabolicPointsEquiv K B₁ S y = q := MulEquiv.apply_symm_apply _ _
  have hq : q.val ∈ upperTriangularSubgroup r (Adeles K) :=
    (mem_upperTriangularSubgroup_iff _).mpr
      ((BlockShape.singletons_mem_parabolic_iff (Adeles K) q.val).mp q.property)
  rw [hK.height_eq hz hg, characterLog_parabolicBlockCharacter, hyq,
    blockDeterminantNorm_singletons q hq j, hqk]
  rw [iwasawaNorm_borel_mul_compact K r j ⟨q.val, hq⟩ k]

private local instance heightSmoothGLFiniteType :
    LocallyOfFiniteType (groupScheme (Fin r) (CommRingCat.of K)).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

/-- On every archimedean slice, `x ↦ log ‖tⱼ(x, b)‖` is a smooth function on the archimedean
group, `t` the Iwasawa diagonal. -/
theorem log_iwasawaNorm_pair_mem_smoothFunctions (b : FiniteAdelicGL K r) (j : Fin r) :
    (fun x : InfiniteAdelicGL K r =>
      ((Real.log (((iwasawaNorm K r j (AdelicGL.pair K r x b) : ℝ≥0ˣ) : ℝ≥0) : ℝ) : ℝ) : ℂ)) ∈
      ArchimedeanGL.smoothFunctions K r := by
  let hs := smoothOfRelativeDimensionStatement (Fin r) (CommRingCat.of K)
  let hK := isIwasawaCompact_blockParabolic K B₁
  have hH := hasSmoothHeightPairings_blockParabolic K B₁ hs
  let f : InfiniteAdelicGroupPoints K GLG → ℂ := fun a =>
    complexParameterPairing K _ ((1 : ℂ) ⊗ₜ parabolicBlockCharacter B₁ (CommRingCat.of K) j)
      (hK.height (AdelicGroupPoints.pair K _ a ((finiteHomeomorph K r).symm b)))
  have h1 := (InfiniteAdelicGroupPoints.isPlotSmooth_iff_contMDiff K _ hs f).mpr
    (hH _ ((finiteHomeomorph K r).symm b))
  have h2 := (GeneralLinearGroupPoints.isPlotSmooth_iff_mem_smoothFunctions K r f).mp h1
  convert h2 using 1
  funext x
  simp only [f, complexParameterPairing_tmul, one_mul]
  rw [height_parabolicBlockCharacter_singletons, adelicHomeomorph_pair,
    (infiniteHomeomorph K r).apply_symm_apply, (finiteHomeomorph K r).apply_symm_apply]

/-- The vector `(log ‖tⱼ(y, b)‖)ⱼ` of logarithmic Iwasawa norms is smooth on every archimedean
slice, in the matrix coordinates of the archimedean group. -/
theorem contMDiff_log_iwasawaNorm_slice (b : FiniteAdelicGL K r) :
    ContMDiff 𝓘(ℝ, ArchimedeanMatrix K r) 𝓘(ℝ, Fin r → ℝ) ∞
      (fun y : ArchimedeanGL K r => fun j : Fin r =>
        Real.log (((iwasawaNorm K r j
          (AdelicGL.pair K r ((archimedeanGLCoordinates K r).symm y) b) : ℝ≥0ˣ) : ℝ≥0) : ℝ)) := by
  refine contMDiff_pi_module_iff.mpr fun j => ?_
  have h : ContMDiff 𝓘(ℝ, ArchimedeanMatrix K r) 𝓘(ℝ, ℂ) ∞
      (fun y : ArchimedeanGL K r => ((Real.log (((iwasawaNorm K r j
        (AdelicGL.pair K r ((archimedeanGLCoordinates K r).symm y) b) : ℝ≥0ˣ) : ℝ≥0) : ℝ) :
          ℝ) : ℂ)) :=
    log_iwasawaNorm_pair_mem_smoothFunctions b j
  have h2 := Complex.reCLM.contMDiff.comp h
  simpa [Function.comp_def] using h2

/-- **Smooth profiles of the height increment.** For every adelic point `a`, every finite adelic
point `b` and every smooth `χ0 : ℝʳ → ℂ`, the function
`x ↦ χ0 (log ‖t(x_b a)‖ - log ‖t(x_b)‖)`, with `x_b = (x, b)` and `t` the Iwasawa diagonal, is
smooth on the archimedean group. -/
theorem iwasawaHeightShiftProfile_mem_smoothFunctions (χ0 : (Fin r → ℝ) → ℂ)
    (hχ0 : ContDiff ℝ ∞ χ0) (a : AdelicGL K r) (b : FiniteAdelicGL K r) :
    (fun x : InfiniteAdelicGL K r => χ0 (fun j =>
      Real.log (((iwasawaNorm K r j (AdelicGL.pair K r x b * a) : ℝ≥0ˣ) : ℝ≥0) : ℝ) -
        Real.log (((iwasawaNorm K r j (AdelicGL.pair K r x b) : ℝ≥0ˣ) : ℝ≥0) : ℝ))) ∈
      ArchimedeanGL.smoothFunctions K r := by
  change ContMDiff 𝓘(ℝ, ArchimedeanMatrix K r) 𝓘(ℝ, ℂ) ∞ (fun y : ArchimedeanGL K r =>
    χ0 (fun j =>
      Real.log (((iwasawaNorm K r j (AdelicGL.pair K r
        ((archimedeanGLCoordinates K r).symm y) b * a) : ℝ≥0ˣ) : ℝ≥0) : ℝ) -
      Real.log (((iwasawaNorm K r j (AdelicGL.pair K r
        ((archimedeanGLCoordinates K r).symm y) b) : ℝ≥0ˣ) : ℝ≥0) : ℝ)))
  have hR : ContMDiff 𝓘(ℝ, ArchimedeanMatrix K r) 𝓘(ℝ, ArchimedeanMatrix K r) ∞
      (fun y : ArchimedeanGL K r => y * archimedeanGLCoordinates K r (AdelicGL.infinite K r a)) :=
    contMDiff_id.mul contMDiff_const
  have h1 := (contMDiff_log_iwasawaNorm_slice (b * AdelicGL.finite K r a)).comp hR
  have h2 := contMDiff_log_iwasawaNorm_slice (K := K) b
  have h3 := hχ0.comp_contMDiff (h1.sub h2)
  convert h3 using 1
  funext y
  simp only [Function.comp_apply, map_mul, ContinuousMulEquiv.symm_apply_apply,
    AdelicGL.pair_mul_right]
  rfl

end Langlands.Covering.GenuineAutomorphic
