import Langlands.Global.GeneralLinearResidualBlockSwapPointClearing
import Langlands.Global.GeneralLinearResidualDatumCompactReduction

/-! # Two-block clearing after a source Levi translation -/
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

attribute [local instance] squareTwistParabolicAffine squareTwistParabolicFiniteType
  squareTwistLeviAffine squareTwistLeviFiniteType

open AdelicBlockParabolic
local notation "w" => blockSwapPoint (F := F) (hab_blockSwap r t)
open GeneralLinearGroupPoints GeneralLinearStandardFamily
open scoped Classical
set_option maxRecDepth 4096

/-- The integral at the identity with a fixed Levi element acting on the left
of the section, before the parameter twist. -/
def blockSwapLeviIntegral (φ : AdelicGL F N → ℂ) (m : FullLevi F B) : ℂ → ℂ :=
  blockSwapPointIntegral F r t (fun x => φ ((B).leviEmbedding (Adeles F) m * x)) 1

theorem HasPairClearing.exp_mul {f : ℂ → ℂ} {cond : Prop} (hf : HasPairClearing f cond)
    (b : ℂ) (hb : ∀ z : ℂ, z.re = 0 → ‖Complex.exp (z * b)‖ = 1) :
    HasPairClearing (fun z => Complex.exp (z * b) * f z) cond := by
  obtain ⟨H, hH, hg, A₀, he⟩ := hf
  refine ⟨fun z => Complex.exp (z * b) * H z,
    fun z hz => (analyticAt_id.mul analyticAt_const).cexp'.mul (hH z hz), ?_, A₀, fun z hz => ?_⟩
  · intro t₀
    obtain ⟨C₀, d, hC, h⟩ := hg t₀
    obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t₀)).exists_bound_of_continuousOn
      (f := fun x : ℝ => Complex.exp (x * b)) (by fun_prop)
    refine ⟨|D| * C₀, d, mul_nonneg (abs_nonneg _) hC, fun z hz => ?_⟩
    have hn : ‖Complex.exp (z * b)‖ ≤ |D| := by
      have hi := hb (z - z.re) (by simp)
      conv_lhs => rw [← sub_add_cancel z (z.re : ℂ), add_mul, Complex.exp_add, norm_mul, hi, one_mul]
      exact (hD z.re hz).trans (le_abs_self D)
    dsimp only
    rw [norm_mul, mul_assoc]
    exact mul_le_mul hn (h z hz) (norm_nonneg _) (abs_nonneg _)
  · dsimp only
    rw [he z hz, mul_left_comm]

private local instance : IsAffine (blockParabolicScheme (Fin N) 𝕜 (blockShapeWeight C)).X.left :=
  blockParabolic_isAffine F C
private local instance : IsClosedImmersion
    (blockParabolicHom (Fin N) 𝕜 (blockShapeWeight C)).hom.hom.left :=
  isClosedSubgroup_blockParabolicHom (Fin N) 𝕜 (blockShapeWeight C)

theorem blockSwapPointIntegral_one (φ : AdelicGL F N → ℂ) (z : ℂ) :
    blockSwapPointIntegral F r t φ 1 z = O φ z 1 := by
  rw [blockSwapPointIntegral_eq, blockSwapLineTargetHeight,
    IsIwasawaCompact.height_of_mem _ (Subgroup.one_mem _), map_zero,
    mul_zero, Complex.exp_zero, mul_one]

variable [CompactSpace (AdeleQuotient F)] {T : Automorphic.CuspidalOperatorRealization F r}
  {T' : Automorphic.CuspidalOperatorRealization F t}

set_option maxHeartbeats 3800000 in
/-- A Levi translation can be moved to the output of the untwisted
operator at the cost of a constant independent of the complex parameter. -/
theorem exists_blockSwapLeviIntegral_eq {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ)
    (m : FullLevi F B) : ∃ (g : A) (d : ℂ), d ≠ 0 ∧ ∀ z : ℂ,
    blockSwapLeviIntegral F r t φ m z = d * O φ z g := by
  let hK := isIwasawaCompact_p_blockIndex F N B
  let hK' := isIwasawaCompact_p_blockIndex F N C
  have hU := (fam).isUnipotentRadical I
  have hV := (fam).isUnipotentRadical J
  let : Smooth ((fam).U J).X.hom := hV.1.smooth
  let : LocallyOfFiniteType ((fam).U J).X.hom := inferInstance
  obtain ⟨c, ret, hw, hret, hop⟩ := exists_blockSwapIntertwiningOperatorOnLine_eq_family F r t
  let : IsIso c := hw.isIso
  obtain ⟨m₀, hm⟩ := surjective_leviPointsHom (F := F) B m
  let x := AdelicGroupPoints.map F ((fam).M I) ((fam).M J) (inv c) m₀
  have hx : AdelicGroupPoints.map F ((fam).M J) ((fam).M I) c x = m₀ := by
    dsimp only [x]
    rw [← map_comp_apply_of_hom, IsIso.inv_hom_id]
    rfl
  let y := AdelicGroupPoints.map F ((fam).M J) ((fam).P I) (c ≫ (fam).l I) x
  let y' := AdelicGroupPoints.map F ((fam).M J) ((fam).P J) ((fam).l J) x
  let a := parameterPower F ((fam).P I) (-halfModulusParameter F ((fam).P I)) y
  let b := parameterPower F ((fam).P J) (-halfModulusParameter F ((fam).P J)) y'
  have ha : a ≠ 0 := parameterPower_ne_zero _ _
  have hb : b ≠ 0 := parameterPower_ne_zero _ _
  let g := AdelicGroupPoints.map F ((fam).P J) G ((fam).p J) y'
  let ψ := fun u => φ ((B).leviEmbedding (Adeles F) m * u)
  have hψ : blockSwapSchemeSection F r t ψ = fun u => blockSwapSchemeSection F r t φ
      (AdelicGroupPoints.map F ((fam).P I) G ((fam).p I) y * u) := by
    funext u
    dsimp only [blockSwapSchemeSection, ψ, y]
    rw [map_mul, map_comp_apply_of_hom, hx, ← map_comp_apply_of_hom,
      ← leviEmbedding_leviPointsHom B, hm]
  have hv := isAutomorphicOn_blockSwapSchemeSection F r t hφ
    (isConnectedReductive_generalLinear F (Fin N)).smoothDimension_spec
  have hu : IsLeftInvariantUnder F G (parabolicUnipotentImage F ((fam).p I) ((fam).iU I))
      (blockSwapSchemeSection F r t φ) := fun u h => hv.1 u (Subgroup.mem_sup_left h)
  refine ⟨g, a⁻¹ * b, mul_ne_zero (inv_ne_zero ha) hb, fun z => ?_⟩
  have he := hK.intertwiningOperator_levi_mul hK' intertwiningStabilizerModulus
    (fam).connectedReductive ((fam).isCompatible I).parabolic hU ((fam).isCompatible I).levi
    ((fam).isCompatible J).parabolic hV ((fam).isCompatible J).levi hw hret hv.2.1.1 hu
    (z • blockSwapLineFamilyParameter F r t) x 1
  apply mul_left_cancel₀ ha
  change a * blockSwapPointIntegral F r t ψ 1 z = a * (a⁻¹ * b * O φ z g)
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ ha, one_mul, blockSwapPointIntegral_one, ← hop ψ,
    hψ, ← hop φ]
  rw [mul_one, mul_assoc] at he
  exact he.symm

set_option maxHeartbeats 1400000 in
theorem HasBlockSwapPointClearing.levi {φ : AdelicGL F N → ℂ}
    (H : HasBlockSwapPointClearing T T' φ) (hφ : IsSection T T' φ) (m : FullLevi F B) :
    HasPairClearing (blockSwapLeviIntegral F r t φ m) (IsBlockSwapSelfPair T T') := by
  obtain ⟨g, d, -, he⟩ := exists_blockSwapLeviIntegral_eq F r t hφ m
  rw [funext he]
  apply HasPairClearing.const_mul
  simp_rw [blockSwapIntertwiningOperatorOnLine_eq_exp_mul, ← mul_neg]
  exact (H g).exp_mul (-blockSwapLineTargetHeight F r t g) fun z hz => by
    rw [mul_neg, ← neg_mul]
    exact norm_exp_blockSwapLineTargetHeight F r t g (by simp [hz])

end Langlands.Global.GeneralLinearResidual
