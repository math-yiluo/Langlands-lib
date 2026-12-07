import Langlands.Automorphic.GeneralLinearCuspidalDatumPacket
import Langlands.Global.AdelicBlockScalarSections
import Langlands.Global.AdelicBlockCompactProjection
import Langlands.Automorphic.GeneralLinearCuspidalDatumWavePacket
import Langlands.Global.GeneralLinearStandardFamilyCompact
import Langlands.GroupScheme.GeneralLinearRelativeDimension
import Langlands.Global.AdelicIwasawaSmoothHeight
import Langlands.Automorphic.GroupSchemeManifoldSmooth
import Langlands.GroupScheme.GeneralLinearSmoothFunctions

/-! # Covariance of the height vector of a cuspidal datum

The height vector `cuspidalDatumHeight d hd g` of the block parabolic is read from any
factorization `g = p k` with `p` in the block parabolic and `k` in the standard maximal compact
subgroup. It is right invariant under the standard maximal compact subgroup and additive under
left multiplication by the block parabolic. The difference of the projected heights of `g a` and
`g` is therefore left invariant under the block parabolic. -/

noncomputable section

open MeasureTheory CategoryTheory AlgebraicGeometry
open scoped Classical NNReal ContDiff Manifold Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.Global.AdelicBlockParabolic
  Langlands.Global.AdelicBlockDeterminantCharacter Langlands.Global.PrimitiveAdelicHeight

variable {F : Type} [Field F] [NumberField F] {n k : ℕ} (d : Fin k → ℕ)
  (hd : ∑ j, (d j + 1) = n)

local notation "B" => cuspidalDatumShape d hd

/-- The height vector of a point of the block parabolic: the logarithms of the idelic norms of
the determinants of its diagonal blocks. -/
def parabolicHeight (p : Full F B) : Fin k → ℝ :=
  fun j => Real.log ((blockDeterminantNorm F B j ((B).leviProjection (Adeles F) p) : ℝ≥0) : ℝ)

theorem parabolicHeight_mul (p p' : Full F B) :
    parabolicHeight d hd (p * p') = parabolicHeight d hd p + parabolicHeight d hd p' := by
  funext j
  simp only [parabolicHeight, Pi.add_apply, map_mul, Units.val_mul, NNReal.coe_mul]
  exact Real.log_mul (NNReal.coe_ne_zero.mpr (Units.ne_zero _))
    (NNReal.coe_ne_zero.mpr (Units.ne_zero _))

/-- The block determinant norms are trivial on the intersection of the block parabolic with the
standard maximal compact subgroup. -/
theorem blockDeterminantNorm_eq_one_of_mem_standardCompact (p : Full F B)
    (hp : p.val ∈ standardCompact F n) (j : Fin k) :
    blockDeterminantNorm F B j ((B).leviProjection (Adeles F) p) = 1 :=
  Langlands.RankinSelberg.LastRowReduction.eq_one_of_isCompact
    (determinantNorm F ((B).size j)).toMonoidHom (determinantNorm F ((B).size j)).continuous
    (standardCompact F ((B).size j)) (isCompact_standardCompact F ((B).size j))
    (leviProjection_mem_standardCompact B F p hp j)

/-- The height vector is read from any parabolic–compact factorization. -/
theorem cuspidalDatumHeight_of_mul (p : Full F B) (q : AdelicGL F n)
    (hq : q ∈ standardCompact F n) :
    cuspidalDatumHeight d hd (p.val * q) = parabolicHeight d hd p := by
  have h : ∃ p' : Full F B, ∃ k' ∈ standardCompact F n, p'.val * k' = p.val * q :=
    ⟨p, q, hq, rfl⟩
  change parabolicHeight d hd h.choose = parabolicHeight d hd p
  obtain ⟨k', hk', hpk'⟩ := h.choose_spec
  have hc : (h.choose⁻¹ * p).val = k' * q⁻¹ := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, hpk',
      mul_inv_cancel_right]
  have hmem : (h.choose⁻¹ * p).val ∈ standardCompact F n := by
    rw [hc]
    exact mul_mem hk' (inv_mem hq)
  funext j
  have h1 := blockDeterminantNorm_eq_one_of_mem_standardCompact d hd _ hmem j
  rw [map_mul, map_inv, map_mul, map_inv, inv_mul_eq_one] at h1
  simp only [parabolicHeight, h1]

/-- The height vector is right invariant under the standard maximal compact subgroup. -/
theorem cuspidalDatumHeight_mul_standardCompact (g q : AdelicGL F n)
    (hq : q ∈ standardCompact F n) :
    cuspidalDatumHeight d hd (g * q) = cuspidalDatumHeight d hd g := by
  obtain ⟨p, k', rfl⟩ := AdelicBlockScalarSections.exists_parabolic_mul_standardCompact F B g
  rw [mul_assoc, cuspidalDatumHeight_of_mul d hd p _ (mul_mem k'.property hq),
    cuspidalDatumHeight_of_mul d hd p _ k'.property]

/-- The height vector is additive under left multiplication by the block parabolic. -/
theorem cuspidalDatumHeight_parabolic_mul (p : Full F B) (g : AdelicGL F n) :
    cuspidalDatumHeight d hd (p.val * g) = parabolicHeight d hd p + cuspidalDatumHeight d hd g := by
  obtain ⟨p', k', rfl⟩ := AdelicBlockScalarSections.exists_parabolic_mul_standardCompact F B g
  rw [← mul_assoc, show p.val * p'.val = (p * p').val from rfl,
    cuspidalDatumHeight_of_mul d hd _ _ k'.property,
    cuspidalDatumHeight_of_mul d hd _ _ k'.property, parabolicHeight_mul]

/-- The centre projection is additive. -/
theorem cuspidalDatumCentreProjection_add (x y : Fin k → ℝ) :
    cuspidalDatumCentreProjection d (x + y) =
      cuspidalDatumCentreProjection d x + cuspidalDatumCentreProjection d y := by
  funext j
  simp only [cuspidalDatumCentreProjection, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_add_distrib]
  ring

/-- The increment of the projected height under right translation by `a`. -/
def cuspidalDatumHeightShift (a g : AdelicGL F n) : Fin k → ℝ :=
  cuspidalDatumCentreProjection d (cuspidalDatumHeight d hd (g * a)) -
    cuspidalDatumCentreProjection d (cuspidalDatumHeight d hd g)

/-- The height increment is left invariant under the block parabolic. -/
theorem cuspidalDatumHeightShift_parabolic_mul (a : AdelicGL F n) (p : Full F B)
    (g : AdelicGL F n) :
    cuspidalDatumHeightShift d hd a (p.val * g) = cuspidalDatumHeightShift d hd a g := by
  simp only [cuspidalDatumHeightShift, mul_assoc, cuspidalDatumHeight_parabolic_mul,
    cuspidalDatumCentreProjection_add]
  abel

section Continuity

open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
  AdelicGroupPoints GeneralLinearGroupPoints GeneralLinearStandardFamily
  Langlands.Global.AdelicBlockEisensteinGeometry
open scoped CategoryTheory.MonObj

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

/-- The height vector of the block parabolic is continuous. -/
theorem continuous_cuspidalDatumHeight :
    Continuous (cuspidalDatumHeight d hd : AdelicGL F n → Fin k → ℝ) := by
  let hK := isIwasawaCompact_p_blockIndex F n (cuspidalDatumShape d hd)
  have h : (cuspidalDatumHeight d hd : AdelicGL F n → Fin k → ℝ) = fun g j =>
      hK.height ((adelicHomeomorph F n).symm g) (blockCharacter F (cuspidalDatumShape d hd) j) := by
    funext g
    have := cuspidalDatumHeight_adelicHomeomorph d hd hK ((adelicHomeomorph F n).symm g)
    rwa [ContinuousMulEquiv.apply_symm_apply] at this
  rw [h]
  exact continuous_pi fun j => (continuous_dualEval F _ _).comp
    (hK.continuous_height.comp (adelicHomeomorph F n).symm.continuous)

theorem continuous_cuspidalDatumHeightShift (a : AdelicGL F n) :
    Continuous (cuspidalDatumHeightShift d hd a) := by
  have hP : Continuous (cuspidalDatumCentreProjection d : (Fin k → ℝ) → Fin k → ℝ) := by
    unfold cuspidalDatumCentreProjection
    fun_prop
  exact (hP.comp ((continuous_cuspidalDatumHeight d hd).comp
    (continuous_id.mul continuous_const))).sub (hP.comp (continuous_cuspidalDatumHeight d hd))

end Continuity

section Smoothness

open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
  AdelicGroupPoints GeneralLinearGroupPoints GeneralLinearStandardFamily
  Langlands.Global.AdelicBlockEisensteinGeometry
open scoped CategoryTheory.MonObj

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

private local instance heightRegularityGLFiniteType (F : Type) [Field F] [NumberField F] (n : ℕ) :
    LocallyOfFiniteType (groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  have := (isConnectedReductive_generalLinear F (Fin n)).smooth
  inferInstance

set_option backward.isDefEq.respectTransparency false

/-- Each coordinate of the height vector is smooth on every archimedean slice. -/
theorem cuspidalDatumHeight_coordinate_mem_smoothFunctions (b : FiniteAdelicGL F n)
    (j : Fin k) :
    (fun x : InfiniteAdelicGL F n =>
      ((cuspidalDatumHeight d hd (AdelicGL.pair F n x b) j : ℝ) : ℂ)) ∈
      ArchimedeanGL.smoothFunctions F n := by
  let hs := smoothOfRelativeDimensionStatement (Fin n) (CommRingCat.of F)
  let hK := isIwasawaCompact_p_blockIndex F n (cuspidalDatumShape d hd)
  have hH := hK.hasSmoothHeightPairings_of_maximal (standardCompactPoints_isMaximalCompact F n) hs
  let f : InfiniteAdelicGroupPoints F (groupScheme (Fin n) (CommRingCat.of F)) → ℂ := fun a =>
    complexParameterPairing F _ ((1 : ℂ) ⊗ₜ blockCharacter F (cuspidalDatumShape d hd) j)
      (hK.height (AdelicGroupPoints.pair F _ a ((finiteHomeomorph F n).symm b)))
  have h1 := (InfiniteAdelicGroupPoints.isPlotSmooth_iff_contMDiff F _ hs f).mpr
    (hH _ ((finiteHomeomorph F n).symm b))
  have h2 := (GeneralLinearGroupPoints.isPlotSmooth_iff_mem_smoothFunctions F n f).mp h1
  convert h2 using 1
  funext x
  simp only [f, complexParameterPairing_tmul, one_mul]
  congr 1
  have h := cuspidalDatumHeight_adelicHomeomorph d hd hK (AdelicGroupPoints.pair F _
    ((infiniteHomeomorph F n).symm x) ((finiteHomeomorph F n).symm b))
  rw [adelicHomeomorph_pair, (infiniteHomeomorph F n).apply_symm_apply,
    (finiteHomeomorph F n).apply_symm_apply] at h
  exact congrFun h j

/-- The height vector is smooth on every archimedean slice, in the matrix coordinates. -/
theorem contMDiff_cuspidalDatumHeight_slice (b : FiniteAdelicGL F n) :
    ContMDiff 𝓘(ℝ, ArchimedeanMatrix F n) 𝓘(ℝ, Fin k → ℝ) ∞
      (fun y : ArchimedeanGL F n => cuspidalDatumHeight d hd
        (AdelicGL.pair F n ((archimedeanGLCoordinates F n).symm y) b)) := by
  refine contMDiff_pi_module_iff.mpr fun j => ?_
  have h : ContMDiff 𝓘(ℝ, ArchimedeanMatrix F n) 𝓘(ℝ, ℂ) ∞
      (fun y : ArchimedeanGL F n => ((cuspidalDatumHeight d hd
        (AdelicGL.pair F n ((archimedeanGLCoordinates F n).symm y) b) j : ℝ) : ℂ)) :=
    cuspidalDatumHeight_coordinate_mem_smoothFunctions d hd b j
  have h2 := Complex.reCLM.contMDiff.comp h
  simpa [Function.comp_def] using h2

/-- **Smooth height profiles.** For a smooth function `χ0` of the projected height increment
`projH(g a) - projH(g)`, the function `x ↦ χ0(projH(x_b a) - projH(x_b))` with
`x_b = (x, b)` is smooth on every archimedean slice. -/
theorem heightShiftProfile_mem_smoothFunctions (χ0 : (Fin k → ℝ) → ℂ)
    (hχ0 : ContDiff ℝ (⊤ : ℕ∞) χ0) (a : AdelicGL F n) (b : FiniteAdelicGL F n) :
    (fun x : InfiniteAdelicGL F n => χ0 (cuspidalDatumHeightShift d hd a (AdelicGL.pair F n x b))) ∈
      ArchimedeanGL.smoothFunctions F n := by
  change ContMDiff 𝓘(ℝ, ArchimedeanMatrix F n) 𝓘(ℝ, ℂ) ∞ (fun y : ArchimedeanGL F n =>
    χ0 (cuspidalDatumHeightShift d hd a
      (AdelicGL.pair F n ((archimedeanGLCoordinates F n).symm y) b)))
  have hP : ContDiff ℝ ∞ (cuspidalDatumCentreProjection d : (Fin k → ℝ) → Fin k → ℝ) := by
    unfold cuspidalDatumCentreProjection
    fun_prop
  have hR : ContMDiff 𝓘(ℝ, ArchimedeanMatrix F n) 𝓘(ℝ, ArchimedeanMatrix F n) ∞
      (fun y : ArchimedeanGL F n => y * archimedeanGLCoordinates F n (AdelicGL.infinite F n a)) :=
    contMDiff_id.mul contMDiff_const
  have h1 := (contMDiff_cuspidalDatumHeight_slice d hd (b * AdelicGL.finite F n a)).comp hR
  have h2 := contMDiff_cuspidalDatumHeight_slice d hd b
  have h3 := hχ0.comp_contMDiff ((hP.comp_contMDiff h1).sub (hP.comp_contMDiff h2))
  convert h3 using 1
  funext y
  simp only [Function.comp_apply, cuspidalDatumHeightShift, map_mul,
    ContinuousMulEquiv.symm_apply_apply, AdelicGL.pair_mul_right]

variable (F) in
/-- **Regularity of the height increment.** For every adelic point `a`, the increment
`g ↦ projH(g a) - projH(g)` of the projected height vector of the block parabolic is left
invariant under the block parabolic and continuous, and every smooth function of it is smooth on
every archimedean slice. -/
def CuspidalDatumHeightShiftRegularityStatement : Prop :=
  ∀ a : AdelicGL F n,
    (∀ (p : Full F (cuspidalDatumShape d hd)) (g : AdelicGL F n),
      cuspidalDatumHeightShift d hd a (p.val * g) = cuspidalDatumHeightShift d hd a g) ∧
    Continuous (cuspidalDatumHeightShift d hd a) ∧
    ∀ (χ0 : (Fin k → ℝ) → ℂ), ContDiff ℝ (⊤ : ℕ∞) χ0 → ∀ b : FiniteAdelicGL F n,
      (fun x : InfiniteAdelicGL F n =>
        χ0 (cuspidalDatumHeightShift d hd a (AdelicGL.pair F n x b))) ∈
        ArchimedeanGL.smoothFunctions F n

theorem cuspidalDatumHeightShiftRegularity :
    CuspidalDatumHeightShiftRegularityStatement F d hd :=
  fun a => ⟨cuspidalDatumHeightShift_parabolic_mul d hd a,
    continuous_cuspidalDatumHeightShift d hd a,
    fun χ0 hχ0 b => heightShiftProfile_mem_smoothFunctions d hd χ0 hχ0 a b⟩

end Smoothness

end Langlands.Automorphic.DiscreteHeckeIsolation
