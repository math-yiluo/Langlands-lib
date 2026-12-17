import Langlands.Global.AdelicIntertwiningImaginaryPointBound
import Langlands.Global.AdelicImaginaryIntertwiningProperties
import Langlands.Global.GeneralLinearResidualDatumPairClearing

/-! # Boundary estimates for the standard integral at a fixed adelic point -/
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj ComplexConjugate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000

namespace Langlands.Global.GeneralLinearResidual

open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
open CuspidalPairEisenstein AdelicBlockEisensteinGeometry
open GeneralLinearStandardFamily (family blockIndex isIwasawaCompact_p_blockIndex)

variable (F : Type) [Field F] [NumberField F] (r t : ℕ)

local notation "N" => (r + t + 2)
local notation "B" => blockShape r t
local notation "C" => blockSwapTargetShape r t
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin N) 𝕜
local notation "A" => AdelicGroupPoints F G
local notation "fam" => family F N
local notation "I" => blockIndex F N B
local notation "J" => blockIndex F N C
local notation "O" => blockSwapIntertwiningOperatorOnLine F r t

private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin N) 𝕜
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin N) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin N) 𝕜
private local instance : LocallyOfFiniteType (G).X.hom := inferInstance
private local instance : Mono (fam).i.hom.hom.left := (fam).maximalSplit.isSplitSubtorus.mono
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
attribute [local instance] squareTwistParabolicAffine squareTwistParabolicFiniteType
  squareTwistLeviAffine squareTwistLeviFiniteType

open AdelicBlockParabolic
local notation "P" => StandardParabolicFamily.P (family F N) I
local notation "w" => blockSwapPoint (F := F) (hab_blockSwap r t)
local notation "std" => MatrixRepresentation.standard (Fin N) 𝕜
local notation "v" => blockSwapLineFamilyParameter F r t

private local instance : Mono (CommGroupScheme.groupHom ((fam).f I)).hom.hom.left :=
  ((fam).rootPresentation I).mono_groupHom_f
open Langlands.GeneralLinear (BlockShape twoBlockWeight)
private local instance : Fintype (relativeWeylGroup (fam).i) :=
  have := ArthurRelative.finite_relativeWeylGroup (fam).connectedReductive (fam).maximalSplit
  Fintype.ofFinite _
private local instance (d : ℕ) (E : BlockShape d) :
    IsAffine (blockParabolicScheme (Fin d) 𝕜 (blockShapeWeight E)).X.left :=
  blockParabolic_isAffine F E

private local instance (d : ℕ) (E : BlockShape d) :
    IsClosedImmersion (blockParabolicHom (Fin d) 𝕜 (blockShapeWeight E)).hom.hom.left :=
  isClosedSubgroup_blockParabolicHom (Fin d) 𝕜 (blockShapeWeight E)

private local instance (d : ℕ) (weight : Fin d → ℤ) :
    IsClosedImmersion (blockUnipotentHom (Fin d) 𝕜 weight).hom.hom.left :=
  isClosedSubgroup_blockUnipotentHom (Fin d) 𝕜 weight

private local instance (d : ℕ) (weight : Fin d → ℤ) :
    IsAffine (blockUnipotentScheme (Fin d) 𝕜 weight).X.left :=
  letI : IsAffineHom (blockUnipotentScheme (Fin d) 𝕜 weight).X.hom :=
    (isClosedSubgroup_blockUnipotentHom (Fin d) 𝕜 weight).isAffineHom
  isAffine_of_isAffineHom (blockUnipotentScheme (Fin d) 𝕜 weight).X.hom

/-- The ordinary block-swap integral of a transported section on the relative
line, evaluated at a specified adelic point. -/
def blockSwapPointIntegral (φ : AdelicGL F N → ℂ) (g : A) (z : ℂ) : ℂ :=
  blockSwapStandardIntegral F r t (blockSwapSchemeSection F r t φ) (z • lineParameter F r t) g

theorem blockSwapPointIntegral_eq (φ : AdelicGL F N → ℂ) (g : A) (z : ℂ) :
    blockSwapPointIntegral F r t φ g z = O φ z g * Complex.exp (z * blockSwapLineTargetHeight F r t g) := by
  rw [blockSwapIntertwiningOperatorOnLine_eq_exp_mul, mul_right_comm,
    ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  rfl

set_option maxHeartbeats 1800000 in
/-- The target height exponential has unit norm on the imaginary axis. -/
theorem norm_exp_blockSwapLineTargetHeight (g : A) {z : ℂ} (hz : z.re = 0) :
    ‖Complex.exp (z * blockSwapLineTargetHeight F r t g)‖ = 1 := by
  obtain ⟨x, hx⟩ := smul_lineParameter_mem_range_imaginaryParameter F r t hz
  unfold blockSwapLineTargetHeight
  rw [← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul, ← map_smul, ← hx,
    weylParameter_imaginaryParameter, Complex.norm_exp, complexParameterPairing_re,
    EisensteinLine.parameterRealPart_imaginaryParameter']
  simp

set_option maxHeartbeats 2400000 in
/-- The norm of the integrand on each vertical line depends only on the real
coordinate. This bounds the integral with its totalized definition as well. -/
theorem blockSwapPointIntegral_vertical_bound (φ : AdelicGL F N → ℂ) (g : A) (a : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ y : ℝ, ‖blockSwapPointIntegral F r t φ g (a + y * Complex.I)‖ ≤ D := by
  let hK := isIwasawaCompact_blockParabolic F B
  let p := blockParabolicHom (Fin N) 𝕜 (blockShapeWeight B)
  let iU := blockUnipotentInclusion F B
  let j := blockUnipotentHom (Fin N) 𝕜 (twoBlockWeight (hba_blockSwap r t))
  let dX := intertwiningMeasure F p iU j (innerAdelicPoint F G w)
  let f (z : ℂ) := hK.intertwiningIntegrand iU j w (blockSwapSchemeSection F r t φ)
    (z • lineParameter F r t) g
  refine ⟨∫ x, ‖f a x‖ ∂dX, integral_nonneg (fun _ => norm_nonneg _), fun y => ?_⟩
  let z : ℂ := a + y * Complex.I
  have hn (x) : ‖f z x‖ = ‖f a x‖ := by
    obtain ⟨u, hu⟩ := smul_lineParameter_mem_range_imaginaryParameter F r t
      (s := (y : ℂ) * Complex.I) (by simp)
    simp only [f, z, add_smul, ← hu, IsIwasawaCompact.intertwiningIntegrand,
      IsIwasawaCompact.parameterTwist, norm_mul, hK.norm_heightPower, map_add,
      EisensteinLine.parameterRealPart_imaginaryParameter', add_zero]
  change ‖∫ x, f z x ∂dX‖ ≤ _
  exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Filter.Eventually.of_forall hn))

variable [CompactSpace (AdeleQuotient F)] {T : Automorphic.CuspidalOperatorRealization F r}
  {T' : Automorphic.CuspidalOperatorRealization F t}

set_option maxHeartbeats 3600000 in
/-- The continued integral of a cuspidal pair with unitary central characters is
analytic and bounded along the imaginary axis at every fixed output point. -/
theorem blockSwapPointIntegral_hasBoundedImaginaryContinuation
    (hT : HasUnitaryCentralCharacter T) (hT' : HasUnitaryCentralCharacter T')
    {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ)
    (g : A) : HasBoundedImaginaryContinuation (blockSwapPointIntegral F r t φ g) := by
  have hs := (isConnectedReductive_generalLinear F (Fin N)).smoothDimension_spec
  have hρ : IsClosedSubgroup std := by
    change IsClosedImmersion (𝟙 (G).X.left)
    infer_instance
  obtain ⟨c, ret, hw, hret, hop⟩ := exists_blockSwapIntertwiningOperatorOnLine_eq_family F r t
  obtain ⟨y, ψ, htw, hψ⟩ := exists_blockSwapSchemeSection_twist F r t hT hT' hφ hs
  have hb := (fam).hasBoundedImaginaryContinuation_intertwiningOperator I J
    (isIwasawaCompact_p_blockIndex F N B) (isIwasawaCompact_p_blockIndex F N C)
    ret w c hret hw std hs (adelicDifferentialCommutator_of_smooth F G hs)
    (standardCompactPoints_isMaximalCompact F N) hρ hψ
    (isAutomorphicOn_blockSwapSchemeSection F r t hφ hs) y htw
    v (isTransverseRegularParameterLine_blockSwap F r t)
    (fun z hz => ⟨_, imaginaryParameter_blockSwapLineImaginaryCoordinate F r t z hz⟩) g
  simp only [hop] at hb
  obtain ⟨σ, D, H, hH, heq, hbd⟩ := hb
  let c := blockSwapLineTargetHeight F r t g
  have ha (z : ℂ) : AnalyticAt ℂ (fun z => Complex.exp (z * c)) z :=
    (analyticAt_id.mul analyticAt_const).cexp'
  refine ⟨σ, D, fun z => H z * Complex.exp (z * c), fun z => (hH z).mul (ha z).meromorphicAt,
    fun z hz => ?_, fun z hz => ⟨((hbd z hz).1).mul (ha z), ?_⟩⟩
  · dsimp only
    rw [heq z hz, blockSwapPointIntegral_eq]
  · rw [norm_mul, norm_exp_blockSwapLineTargetHeight F r t g hz, mul_one]
    exact (hbd z hz).2

set_option maxHeartbeats 4000000 in
/-- Far to the right the ordinary integral is continuous in the line parameter,
with one half-plane for all output points. -/
theorem exists_continuousAt_blockSwapPointIntegral {φ : AdelicGL F N → ℂ}
    (hφ : IsSection T T' φ) :
    ∃ σ : ℝ, ∀ (g : A) (z : ℂ), σ < z.re → ContinuousAt (blockSwapPointIntegral F r t φ g) z := by
  have hs := (isConnectedReductive_generalLinear F (Fin N)).smoothDimension_spec
  have hρ : IsClosedSubgroup std := by
    change IsClosedImmersion (𝟙 (G).X.left)
    infer_instance
  obtain ⟨c, ret, hw, _, hop⟩ := exists_blockSwapIntertwiningOperatorOnLine_eq_family F r t
  let hI := isIwasawaCompact_p_blockIndex F N B
  let hJ := isIwasawaCompact_p_blockIndex F N C
  let root := (fam).rootPresentation I
  have hG := (fam).connectedReductive
  have hA := ((fam).isCompatible I).splitComponent.isCentralSplitTorus.1.1
  have hT := (fam).maximalSplit.isSplitSubtorus.1
  obtain ⟨R, hR⟩ := intertwiningRegularHolomorphy F G P ((fam).M I) ((fam).U I)
    ((fam).P J) ((fam).M J) ((fam).U J) ((fam).A I) ((fam).p I) ((fam).iU I)
    ((fam).l I) ((fam).a I) root hA hT ((fam).p J) ((fam).iU J) ((fam).l J) ret w c
    hG ((fam).isUnipotentRadical I) ((fam).isCompatible J).parabolic
    ((fam).isUnipotentRadical J) ((fam).isCompatible J).levi
    ((fam).isIso_subgroupMultiplication_levi_radical J) hw _ hI hJ std hs
    (adelicDifferentialCommutator_of_smooth F G hs) (blockSwapSchemeSection F r t φ)
    (standardCompactPoints_isMaximalCompact F N) hρ (isAutomorphicOn_blockSwapSchemeSection F r t hφ hs)
  obtain ⟨σ, hσ⟩ := exists_isRegularParameter_blockSwapLineFamilyParameter F r t R
  let : FiniteDimensional ℂ (ComplexCharacterParameter F P) := EisensteinLine.finiteDimensional_parameters root hG
  let n := Module.finrank ℂ (ComplexCharacterParameter F P)
  let e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P := (Module.finBasis ℂ _).equivFun.symm
  let L (z : ℂ) := z • e.symm v
  have hL (z : ℂ) : e (L z) = z • v := by simp [L]
  let U := {z : ℂ | σ < z.re}
  refine ⟨σ, fun g z hz => ?_⟩
  have hcont : ContinuousOn (fun z => O φ z g) U := by
    have h := (hR n e g).continuousOn.comp (show ContinuousOn L U from
      (continuous_id.smul continuous_const).continuousOn) (by
        intro u hu
        change root.IsRegularParameter hA hT R (e (L u))
        rw [hL]
        exact hσ u hu)
    simpa only [Function.comp_def, hL, hop] using h
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  rw [show blockSwapPointIntegral F r t φ g = fun u =>
      O φ u g * Complex.exp (u * blockSwapLineTargetHeight F r t g) from
    funext (blockSwapPointIntegral_eq F r t φ g)]
  exact (hcont.continuousAt (hU.mem_nhds hz)).mul
    (continuousAt_id.mul continuousAt_const).cexp

/-- Once the pole profile and quotient growth hold, the ordinary integral has
the exact pair clearing, with no extra factor when `cond` is false. -/
theorem blockSwapPointIntegral_hasPairClearing
    (hT : HasUnitaryCentralCharacter T) (hT' : HasUnitaryCentralCharacter T')
    {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ) (g : A) {cond : Prop}
    (hp : HasContinuationWithPoleProfile (blockSwapPointIntegral F r t φ g) cond)
    (hq : HasRightQuotientContinuation (blockSwapPointIntegral F r t φ g)) :
    HasPairClearing (blockSwapPointIntegral F r t φ g) cond := by
  obtain ⟨H, σ, hH⟩ := exists_isBoundedContourContinuation hp
    (blockSwapPointIntegral_hasBoundedImaginaryContinuation F r t hT hT' hφ g)
    ⟨0, fun a _ => blockSwapPointIntegral_vertical_bound F r t φ g a⟩
  obtain ⟨s, hs⟩ := exists_continuousAt_blockSwapPointIntegral F r t hφ
  exact HasPairClearing.of_quotient hH hq (hs g)

end Langlands.Global.GeneralLinearResidual
