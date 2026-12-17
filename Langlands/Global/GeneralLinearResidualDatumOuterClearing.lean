import Langlands.Global.GeneralLinearResidualDatumOuterSection
import Langlands.Global.GeneralLinearResidualBlockSwapLeviClearing
import Langlands.Global.GeneralLinearResidualDatumAdjacentIntegral
import Langlands.Global.GeneralLinearAdjacentSwapSectionEulerProduct

/-! # Adjacent permutation values from pointwise two-block clearing -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 3500000
namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints GeneralLinearGroupPoints
open GeneralLinearStandardFamily StandardParabolicFamily
open AdelicBlockEisensteinGeometry
open Langlands.Automorphic.GroupSchemeFunctions

open Automorphic Automorphic.DiscreteHeckeIsolation AdelicBlockParabolic PrimitiveAdelicHeight
open GeneralLinearIntertwiningLevi CuspidalPairEisenstein AdelicBlockScalarSections
open CuspidalPairPoles (IsTrivialOnSplitCentre)
open Automorphic.RealPlaceNormPowerTwist (normPower_adelicDeterminant)
open private determinantNorm_openCell blockSwapStandardIntegral_at_one from
  Langlands.Global.GeneralLinearAdjacentSwapSectionEulerProduct
open private adjacentSwapMatrixEmbedding_levi from Langlands.Global.GeneralLinearAdjacentSwapSectionSlice
open MeasureTheory
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType

variable {F : Type} [Field F] [NumberField F]
private local instance (a b : ℕ) : MeasurableSpace (Matrix (Fin a) (Fin b) (Adeles F)) := borel _
private local instance (a b : ℕ) : BorelSpace (Matrix (Fin a) (Fin b) (Adeles F)) := ⟨rfl⟩

variable {k n : ℕ} {m : Fin k → ℕ} (hm : ∑ i, (m i + 1) = n + 1)
variable (j : ℕ) (h : j + 1 < k)
local notation "N" => (n + 1)
local notation "B" => CuspidalBlockInduction.blockShape hm
local notation "i₀" => (Fin.mk j (Nat.lt_of_succ_lt h) : Fin k)
local notation "i₁" => (Fin.mk (j + 1) h : Fin k)
local notation "P" => CuspidalPairEisenstein.blockShape (m i₀) (m i₁)
local notation "ι" => adjacentSwapMatrixEmbedding B j h (r := m i₀) (t := m i₁) rfl rfl
local notation "s₀" => adjacentSwapRestrictionExponent B j
local notation "Ad" => AdelicGroupPoints F (groupScheme (Fin N) (CommRingCat.of F))
local notation "R" => (m i₀ + m i₁ + 2)

/-- Split an ambient Levi element into its complementary coordinates and
the image of an element in the two-block Levi. -/
theorem exists_adjacentLeviPair (X : FullLevi F B) :
    ∃ (M : FullLevi F B) (z : FullLevi F P), M i₀ = 1 ∧ M i₁ = 1 ∧
      X = M * adjacentSwapLeviPair B j h z := by
  let z : FullLevi F P := Oneplace.leviOf (X i₀) (X i₁)
  refine ⟨X * (adjacentSwapLeviPair B j h z)⁻¹, z, ?_, ?_, by group⟩
  · rw [Pi.mul_apply, Pi.inv_apply, adjacentSwapLeviPair_zero]
    exact mul_inv_cancel _
  · rw [Pi.mul_apply, Pi.inv_apply, adjacentSwapLeviPair_one]
    exact mul_inv_cancel _

private theorem translated_kernel (M : FullLevi F B) (z : FullLevi F P)
    (φ : AdelicGL F N → ℂ) (l : standardCompact F N) (s : ℂ)
    (Y : Matrix (Fin (m i₁ + 1)) (Fin (m i₀ + 1)) (Adeles F)) :
    blockSwapTwistedKernel (fun x => adjacentOuterSection hm j h M φ l
      ((P).leviEmbedding (Adeles F) z * x)) s 1 Y =
    ((HeckeCharacter.normPower F s₀).adelicDeterminant R
      ((P).leviEmbedding (Adeles F) z) : ℂ) * blockSwapTwistedKernel (fun x =>
      φ ((B).leviEmbedding (Adeles F) (M * adjacentSwapLeviPair B j h z) * (ι x * l.val))) s 1 Y := by
  simp only [blockSwapTwistedKernel, Oneplace.twisted, mul_one, adjacentOuterSection,
    adjacentSwapTwistedRestriction_apply]
  rw [map_mul ((HeckeCharacter.normPower F s₀).adelicDeterminant R)]
  have hd : (HeckeCharacter.normPower F s₀).adelicDeterminant R
      (openCellWeyl F (m i₀) (m i₁) * openCellUnipotent F (m i₀) (m i₁) Y) = 1 := by
    apply Units.ext
    rw [normPower_adelicDeterminant, determinantNorm_openCell]
    simp
  rw [hd, mul_one, map_mul, adjacentSwapMatrixEmbedding_levi hm j h,
    map_mul ((B).leviEmbedding (Adeles F))]
  simp only [mul_assoc]

/-- On the open cell the determinant correction for the two-block section
contributes just the character of the internal Levi coordinate. -/
theorem adjacentOuterSection_leviIntegral (M : FullLevi F B) (z : FullLevi F P)
    (φ : AdelicGL F N → ℂ) (l : standardCompact F N) (s : ℂ) :
    blockSwapLeviIntegral F (m i₀) (m i₁) (adjacentOuterSection hm j h M φ l) z s =
    ((HeckeCharacter.normPower F s₀).adelicDeterminant R
      ((P).leviEmbedding (Adeles F) z) : ℂ) * blockSwapPointIntegral F (m i₀) (m i₁)
      (fun x => φ ((B).leviEmbedding (Adeles F) (M * adjacentSwapLeviPair B j h z) *
        (ι x * l.val))) 1 s := by
  unfold blockSwapLeviIntegral blockSwapPointIntegral
  rw [blockSwapStandardIntegral_at_one, blockSwapStandardIntegral_at_one, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall (translated_kernel hm j h M z φ l s))

variable [CompactSpace (AdeleQuotient F)]

/-- Pointwise clearing of all restrictions at fixed complementary Levi arguments. -/
def HasOuterClearing (T : ∀ i, CuspidalOperatorRealization F (m i))
    (φ : AdelicGL F N → ℂ) : Prop :=
  ∀ M : FullLevi F B, M i₀ = 1 → M i₁ = 1 → ∀ l : standardCompact F N,
    HasBlockSwapPointClearing (T i₀) (dualRealization (T i₁)) (adjacentOuterSection hm j h M φ l)

theorem isBlockSwapSelfPair_dual_iff {r t : ℕ} (S : CuspidalOperatorRealization F r)
    (T : CuspidalOperatorRealization F t) : IsBlockSwapSelfPair S (dualRealization T) ↔
      (⟨r, S.isoClass⟩ : PositiveRankCuspidalClass F) = ⟨t, T.isoClass⟩ := by
  rw [IsBlockSwapSelfPair, GeneralLinearIntertwiningLevi.dualRealization_dualRealization]
  constructor
  · rintro ⟨rfl, hST⟩
    exact (PositiveRankCuspidalClass.ofFixedRank_isoClass_eq_iff _ _).mpr hST
  · intro hST
    have hrt : r = t := congrArg PositiveRankCuspidalClass.rankIndex hST
    subst t
    exact ⟨rfl, (PositiveRankCuspidalClass.ofFixedRank_isoClass_eq_iff _ _).mp hST⟩

/-- Reduction of the adjacent operator on a cuspidal datum section to
pointwise clearing for its two-block restrictions. -/
theorem HasOuterClearing.adjacent {T : ∀ i, CuspidalOperatorRealization F (m i)}
    {φ : AdelicGL F N → ℂ} (H : HasOuterClearing hm j h T φ)
    (hT : ∀ i, IsTrivialOnSplitCentre (T i)) (hφ : IsCuspidalDatumSection m hm T φ) (p : Ad) :
    HasAdjacentValue F (cuspidalDatumShape m hm) i₀ i₁
      ((⟨m i₀, (T i₀).isoClass⟩ : PositiveRankCuspidalClass F) = ⟨m i₁, (T i₁).isoClass⟩)
      (φ ∘ adelicHomeomorph F N) p := by
  rw [← isBlockSwapSelfPair_dual_iff]
  refine HasAdjacentValue.of_blockSwap F B j h (r := m i₀) (t := m i₁) rfl rfl
    (DatumGramContour.mem_datumAutomorphicSpace hT hφ) (fun x k' => ?_) p
  let l : standardCompact F N := ⟨adelicEquiv F N k'.val, k'.property⟩
  obtain ⟨M, z, h₀, h₁, hx⟩ := exists_adjacentLeviPair hm j h (leviPointsHom B x)
  have hψ := adjacentOuterSection_isSection hm j h M h₀ h₁ l (T := T) (φ := φ) hφ
  have hc := HasBlockSwapPointClearing.levi F (m i₀) (m i₁) (H M h₀ h₁ l) hψ z
  let a : ℂˣ := (HeckeCharacter.normPower F s₀).adelicDeterminant R ((P).leviEmbedding (Adeles F) z)
  let f := fun g => φ ((B).leviEmbedding (Adeles F) (leviPointsHom B x) * g)
  have he : datumLeviTranslate F B x (φ ∘ adelicHomeomorph F N) = f ∘ adelicEquiv F N := by
    funext g
    simp only [datumLeviTranslate, Function.comp_apply, map_mul, f, leviEmbedding_leviPointsHom]
    rfl
  have hk : k'.val = (adelicEquiv F N).symm l.val := ((adelicEquiv F N).symm_apply_apply k'.val).symm
  have hr : adjacentDatumRestriction F B j h (r := m i₀) (t := m i₁) rfl rfl
      (datumLeviTranslate F B x (φ ∘ adelicHomeomorph F N)) k' =
      blockSwapSchemeSection F (m i₀) (m i₁) (fun y => f (ι y * l.val)) := by
    unfold adjacentDatumRestriction
    rw [he, hk, ← blockSwapSchemeSection_adjacentSwapRestriction B j h (r := m i₀) (t := m i₁) rfl rfl]
    exact congrArg (blockSwapSchemeSection F (m i₀) (m i₁))
      (funext (adjacentSwapRestriction_eq_matrix B j h rfl rfl f l.val))
  rw [hr]
  convert hc.const_mul (a : ℂ)⁻¹ using 1
  funext s
  dsimp only [f]
  rw [hx, adjacentOuterSection_leviIntegral, ← mul_assoc, inv_mul_cancel₀ (Units.ne_zero a), one_mul]
  rfl

end Langlands.Global.GeneralLinearResidual
