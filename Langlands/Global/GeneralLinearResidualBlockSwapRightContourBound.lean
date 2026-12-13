import Langlands.Global.GeneralLinearResidualBlockSwapGramPairing
import Langlands.Global.AdelicConvergentIntertwiningShift
import Langlands.Global.AdelicCuspidalCompactSliceDecay
import Langlands.Global.AdelicCuspidalPairingConvolution
import Langlands.Global.AdelicParameterTwistCenterFiniteReduction

/-! # Uniform bounds at the right boundary of the two-block contour -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000

namespace Langlands.Global.GeneralLinearResidual

open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints RepresentationGrowth
open CuspidalPairEisenstein AdelicBlockEisensteinGeometry
open GeneralLinearStandardFamily (family blockIndex isIwasawaCompact_p_blockIndex
  isMaximalCompactSubgroup_levi_blockIndex)

variable (F : Type) [Field F] [NumberField F] (r t : ℕ)

local notation "N" => (r + t + 2)
local notation "B" => blockShape r t
local notation "C" => blockSwapTargetShape r t
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin N) 𝕜
local notation "A" => AdelicGroupPoints F G
local notation "K" => standardCompactPoints F N
local notation "Kinf" => Subgroup.comap (ContinuousMonoidHom.toMonoidHom (ofInfinite F G))
  (standardCompactPoints F N)
local notation "fam" => family F N
local notation "I" => blockIndex F N B
local notation "J" => blockIndex F N C
local notation "P" => StandardParabolicFamily.P (family F N) I
local notation "M" => StandardParabolicFamily.M (family F N) J
local notation "w" => blockSwapPoint (F := F) (hab_blockSwap r t)

private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin N) 𝕜
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin N) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin N) 𝕜
private local instance : LocallyOfFiniteType (G).X.hom := inferInstance
private local instance : Mono (fam).i.hom.hom.left := (fam).maximalSplit.isSplitSubtorus.mono
private local instance : Mono (CommGroupScheme.groupHom ((fam).f I)).hom.hom.left :=
  ((fam).rootPresentation I).mono_groupHom_f

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

/-- Uniform boundedness of the scalar Gram pairing over a vertical line and
over all points of the standard maximal compact subgroup. -/
def HasUniformBlockSwapRightLineBound (φ : AdelicGL F N → ℂ) (test : A → ℂ) (a : ℝ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ (y : ℝ) (k : K),
    ‖blockSwapLeviPairingOnLine F r t φ test k.val ((a : ℂ) + (y : ℂ) * Complex.I)‖ ≤ D

/-- Uniform boundedness before integration over the norm-one Levi quotient,
including the compact point and imaginary parameter. -/
def HasUniformBlockSwapRightLineIntegrandBound
    (φ : AdelicGL F N → ℂ) (test : A → ℂ) (a : ℝ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ (y : ℝ) (k : K) (q : NormOneRationalQuotient F M),
    ‖(fam).leviPairingIntegrand J
      (blockSwapIntertwiningOperatorOnLine F r t φ ((a : ℂ) + (y : ℂ) * Complex.I))
      k.val ((fam).leviFibre J test k.val) q‖ ≤ D

set_option maxHeartbeats 4000000 in
/-- On every sufficiently far right vertical line, one constant bounds the
pairing integrand at all compact points and norm-one quotient classes. -/
theorem exists_hasUniformBlockSwapRightLineIntegrandBound
    [Fintype (relativeWeylGroup (fam).i)] {d nρ : ℕ}
    (rho : MatrixRepresentation G (Fin nρ)) (hN : 0 < nρ)
    (hsmooth : SmoothOfRelativeDimension d (G).X.hom) (hρ : IsClosedSubgroup rho)
    {φ : AdelicGL F N → ℂ} {test : A → ℂ}
    (hφ : (fam).IsAutomorphicOn hsmooth Kinf rho I (blockSwapSchemeSection F r t φ))
    (hψ : (fam).IsAutomorphicOn hsmooth Kinf rho J test)
    (hψcusp : (fam).IsCuspidalAlong J test) :
    ∃ a₀ : ℝ, ∀ a : ℝ, a₀ < a → HasUniformBlockSwapRightLineIntegrandBound F r t φ test a := by
  let hI := isIwasawaCompact_p_blockIndex F N B
  let hJ := isIwasawaCompact_p_blockIndex F N C
  let φ₀ := blockSwapSchemeSection F r t φ
  let e := blockSwapLineCoordinates F r t
  let e' := (2 * Real.pi) • e
  let L := map F M G ((fam).l J ≫ (fam).p J)
  let H := adelicHeight F G rho
  obtain ⟨c, ret, hw, _, hop⟩ := exists_blockSwapIntertwiningOperatorOnLine_eq_family F r t
  obtain ⟨R, hR⟩ := (fam).exists_shiftedIntertwiningIntegral_bounds (n := 1) I J hI rho hN hρ
    hφ.2.1.1 hφ.1 hφ.2.2.2.2
  obtain ⟨a₀, ha₀⟩ := exists_isRegularParameter_blockSwapLineFamilyParameter F r t R
  refine ⟨a₀, fun a ha => ?_⟩
  let s : Fin 1 → ℝ := fun _ => a
  let σ := realToComplexParameter P (e s)
  let lam (x : Fin 1 → ℝ) := σ + imaginaryParameter F P (e' x)
  let E (x : Fin 1 → ℝ) := hI.intertwiningIntegral ((fam).iU I) ((fam).iU J ≫ (fam).p J)
    w φ₀ (lam x)
  have hline (x : Fin 1 → ℝ) :
      lam x = ((a : ℂ) + ((2 * Real.pi * x 0 : ℝ) : ℂ) * Complex.I) •
        blockSwapLineFamilyParameter F r t :=
    blockSwapLineCoordinates_vertical F r t s x
  have hσ : σ = (a : ℂ) • blockSwapLineFamilyParameter F r t := by
    simpa [lam, Pi.zero_apply] using hline 0
  have hreg := ha₀ (a : ℂ) (by simpa using ha)
  rw [← hσ] at hreg
  obtain ⟨_, hInvE, D, dE, hD, hdE, hE⟩ := hR σ hreg w c hw e'
  let hKmax := standardCompactPoints_isMaximalCompact F N
  have hSlice (k : K) := (fam).isLeviCuspForm_inducingCompactSlice J hKmax rho hsmooth hρ hψ hψcusp k
  obtain ⟨S, hS, hRep⟩ := (fam).exists_uniformWeightedBound_of_cuspidalCompactSlices J hKmax
    (isMaximalCompactSubgroup_levi_blockIndex F N C) rho hN hsmooth test hψ hSlice dE
  obtain ⟨L₀, hL₀⟩ := (hKmax.1.image (continuous_adelicHeight F G rho hN)).bddAbove
  let L₁ := max L₀ 1
  have hL₁ : 0 ≤ L₁ := zero_le_one.trans (le_max_right _ _)
  have hKheight (k : K) : H k.val ≤ L₁ :=
    (hL₀ ⟨k.val, k.property, rfl⟩).trans (le_max_left _ _)
  have hH (g : A) : 0 ≤ H g := zero_le_one.trans (one_le_adelicHeight F G rho hN g)
  have hPair (x : Fin 1 → ℝ) (k : K) (q : NormOneRationalQuotient F M) :
      (fam).leviPairingIntegrand J (blockSwapIntertwiningOperatorOnLine F r t φ
        ((a : ℂ) + ((2 * Real.pi * x 0 : ℝ) : ℂ) * Complex.I))
        k.val ((fam).leviFibre J test k.val) q =
      (fam).leviPairingIntegrand J (E x) k.val ((fam).leviFibre J test k.val) q := by
    let ν := weylParameter ((fam).l I) c ret (lam x)
    have hOne : hJ.heightPower ν k.val = 1 := by
      simpa only [one_mul, hJ.heightPower_one] using hJ.heightPower_mul_right ν 1 k.property
    have hTwist (g : A) :
        hJ.parameterTwist (blockSwapIntertwiningOperatorOnLine F r t φ
          ((a : ℂ) + ((2 * Real.pi * x 0 : ℝ) : ℂ) * Complex.I)) ν g = E x g := by
      rw [← hop, ← hline x]
      exact hI.parameterTwist_intertwiningOperator hJ ((fam).iU I) ((fam).l I) ((fam).iU J)
        c ret w φ₀ (lam x) g
    rw [← funext hTwist]
    simp only [StandardParabolicFamily.leviPairingIntegrand, IsIwasawaCompact.parameterTwist,
      (fam).heightPower_normOneLevi_mul_self J hJ, hOne, mul_one]
  refine ⟨D * L₁ ^ dE * S, by positivity, fun y k q => ?_⟩
  let x : Fin 1 → ℝ := fun _ => y / (2 * Real.pi)
  have hπ : 2 * Real.pi ≠ 0 := by positivity
  have hy : 2 * Real.pi * x 0 = y := mul_div_cancel₀ _ hπ
  rw [← hy, hPair x k q]
  obtain ⟨m, hm, hmW⟩ := hRep q
  rw [← hm, (fam).leviPairingIntegrand_mk_of_leviInvariant J
    (fun v g => hInvE x _ ⟨v, rfl⟩ g) (hSlice k).1.1, norm_mul, Complex.norm_conj]
  change ‖E x (L m.val * k.val)‖ * ‖test (L m.val * k.val)‖ ≤ D * L₁ ^ dE * S
  have hProd : H (L m.val * k.val) ^ dE ≤ H (L m.val) ^ dE * L₁ ^ dE := by
    rw [← Real.mul_rpow (hH _) hL₁]
    exact Real.rpow_le_rpow (hH _)
      ((adelicHeight_mul_le F G rho hN _ _).trans
        (mul_le_mul_of_nonneg_left (hKheight k) (hH _))) hdE
  calc
    _ ≤ D * (H (L m.val) ^ dE * L₁ ^ dE) * ‖test (L m.val * k.val)‖ :=
      mul_le_mul_of_nonneg_right ((hE x _).trans (mul_le_mul_of_nonneg_left hProd hD)) (norm_nonneg _)
    _ = D * L₁ ^ dE * (‖test (L m.val * k.val)‖ * H (L m.val) ^ dE) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hmW k) (by positivity)

set_option maxHeartbeats 1500000 in
/-- On every sufficiently far right vertical line the two-block Levi pairing
is uniformly bounded in the imaginary parameter and the compact point. -/
theorem exists_hasUniformBlockSwapRightLineBound
    [Fintype (relativeWeylGroup (fam).i)] {d nρ : ℕ}
    (rho : MatrixRepresentation G (Fin nρ)) (hN : 0 < nρ)
    (hsmooth : SmoothOfRelativeDimension d (G).X.hom) (hρ : IsClosedSubgroup rho)
    {φ : AdelicGL F N → ℂ} {test : A → ℂ}
    (hφ : (fam).IsAutomorphicOn hsmooth Kinf rho I (blockSwapSchemeSection F r t φ))
    (hψ : (fam).IsAutomorphicOn hsmooth Kinf rho J test)
    (hψcusp : (fam).IsCuspidalAlong J test) :
    ∃ a₀ : ℝ, ∀ a : ℝ, a₀ < a → HasUniformBlockSwapRightLineBound F r t φ test a := by
  let dM := normOneRationalQuotientHaarMeasure F M
  let : IsFiniteMeasure dM :=
    connectedReductiveFiniteVolume F M ((fam).isCompatible J).levi.isConnectedReductive
  obtain ⟨a₀, ha₀⟩ :=
    exists_hasUniformBlockSwapRightLineIntegrandBound F r t rho hN hsmooth hρ hφ hψ hψcusp
  refine ⟨a₀, fun a ha => ?_⟩
  obtain ⟨D, hD, hbound⟩ := ha₀ a ha
  refine ⟨D * dM.real Set.univ, mul_nonneg hD (by positivity), fun y k => ?_⟩
  exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall (hbound y k))

end Langlands.Global.GeneralLinearResidual
