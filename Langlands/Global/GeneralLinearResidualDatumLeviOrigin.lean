import Langlands.Global.GeneralLinearResidualDatumNormalizedCompact
import Langlands.Global.GeneralLinearResidualDatumClearedOrigin
import Langlands.Global.GeneralLinearResidualDatumOuterClearing

/-! # The normalized two-block value at zero implies the adjacent sign -/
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
open private adjacentSwapMatrixEmbedding_levi inv_leviHalfCharacter_mul_restrictionNormPower
  from Langlands.Global.GeneralLinearAdjacentSwapSectionSlice
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType

variable {F : Type} [Field F] [NumberField F]
open AdelicBlockDeterminantCharacter
open private shape_eq from Langlands.Global.GeneralLinearResidualDatumImageSection

/-- After multiplication by the possible pole factor, the normalized Levi
integral at zero gives the normalized input at the exchanged Levi argument. -/
def HasBlockSwapLeviOrigin (r t : ℕ) (ψ : AdelicGL F (r + t + 2) → ℂ) : Prop :=
  ∀ z z' : FullLevi F (blockShape r t), HEq (z (1 : Fin 2)) (z' (0 : Fin 2)) →
    HEq (z (0 : Fin 2)) (z' (1 : Fin 2)) →
    ∃ R : ℂ → ℂ, (∀ s : ℂ, 0 ≤ s.re → AnalyticAt ℂ R s) ∧
      R 0 = normalizedSlice F (blockShape r t) ψ 1 z' ∧
      ∃ A : ℝ, ∀ s : ℂ, A < s.re → R s = (s - 1) *
        ((leviHalfCharacter F (blockShape r t) z : ℂ)⁻¹ * blockSwapLeviIntegral F r t ψ z s)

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
local notation "τ" => Equiv.swap i₀ i₁
local notation "K₀" => standardCompactPoints F N
local notation "J" => blockIndex F N B
local notation "M₀" => AdelicGroupPoints F (StandardParabolicFamily.M (family F N) J)
local notation "H₀" => leviHalfCharacter F B
local notation "H₁" => leviHalfCharacter F P
local notation "pair" => adjacentSwapLeviPair B j h

private theorem separate_reordered {X Y : FullLevi F B} (hXY : IsReorderedLevi F B τ X Y) :
    ∃ (M : FullLevi F B) (z z' : FullLevi F P), M i₀ = 1 ∧ M i₁ = 1 ∧
      X = M * pair z ∧ Y = M * pair z' ∧
      HEq (z (1 : Fin 2)) (z' (0 : Fin 2)) ∧ HEq (z (0 : Fin 2)) (z' (1 : Fin 2)) := by
  obtain ⟨M,z,h₀,h₁,rfl⟩ := exists_adjacentLeviPair hm j h X
  obtain ⟨M',z',h₀',h₁',rfl⟩ := exists_adjacentLeviPair hm j h Y
  have he : M = M' := by
    funext i
    by_cases hi : i = i₀
    · subst i
      exact h₀.trans h₀'.symm
    by_cases hi' : i = i₁
    · subst i
      exact h₁.trans h₁'.symm
    have hi₀ : i.val ≠ j := fun e => hi (Fin.ext e)
    have hi₁ : i.val ≠ j+1 := fun e => hi' (Fin.ext e)
    have ht := hXY i
    rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hi hi', Pi.mul_apply, Pi.mul_apply,
      adjacentSwapLeviPair_of_ne B j h z i hi₀ hi₁,
      adjacentSwapLeviPair_of_ne B j h z' i hi₀ hi₁, mul_one, mul_one] at ht
    exact eq_of_heq ht
  subst M'
  refine ⟨M,z,z',h₀,h₁,rfl,rfl,?_,?_⟩
  · have ht := hXY i₀
    rw [Equiv.symm_swap, Equiv.swap_apply_left] at ht
    simpa only [Pi.mul_apply, adjacentSwapLeviPair_zero, adjacentSwapLeviPair_one,
      h₀,h₁,one_mul] using ht
  · have ht := hXY i₁
    rw [Equiv.symm_swap, Equiv.swap_apply_right] at ht
    simpa only [Pi.mul_apply, adjacentSwapLeviPair_zero, adjacentSwapLeviPair_one,
      h₀,h₁,one_mul] using ht

private theorem outer_input (φ : AdelicGL F N → ℂ) (M : FullLevi F B) (l : standardCompact F N)
    (z : FullLevi F P) : normalizedSlice F B φ l (M * pair z) =
      (H₀ M : ℂ)⁻¹ * normalizedSlice F P (adjacentOuterSection hm j h M φ l) 1 z := by
  have he : (H₁ z : ℂ)⁻¹ * ((HeckeCharacter.normPower F s₀).adelicDeterminant R
      ((P).leviEmbedding (Adeles F) z) : ℂ) = (H₀ (pair z) : ℂ)⁻¹ :=
    inv_leviHalfCharacter_mul_restrictionNormPower hm j h z
  simp only [normalizedSlice, adjacentOuterSection, Subgroup.coe_one, mul_one,
    adjacentSwapTwistedRestriction_apply]
  rw [map_mul H₀, Units.val_mul, mul_inv_rev, map_mul ((B).leviEmbedding (Adeles F)),
    adjacentSwapMatrixEmbedding_levi hm j h, ← mul_assoc (H₁ z : ℂ)⁻¹, he]
  simp only [mul_assoc]
  rw [mul_left_comm]

private theorem outer_output {φ : AdelicGL F N → ℂ}
    (hv : φ ∘ adelicHomeomorph F N ∈ datumAutomorphicSpace F B)
    (x : M₀) (k' : K₀) (M : FullLevi F B) (z : FullLevi F P)
    (hx : leviPointsHom B x = M * pair z) (s : Fin k → ℂ) :
    let l : standardCompact F N := ⟨adelicEquiv F N k'.val, k'.property⟩
    (H₀ (leviPointsHom B x) : ℂ)⁻¹ * datumPermutationOperator F B τ
        (datumLeviTranslate F B x (φ ∘ adelicHomeomorph F N)) s k'.val =
      (H₀ M : ℂ)⁻¹ * ((H₁ z : ℂ)⁻¹ * blockSwapLeviIntegral F (m i₀) (m i₁)
        (adjacentOuterSection hm j h M φ l) z (s i₀ - s i₁)) := by
  intro l
  obtain ⟨hcont,hu⟩ := datumLeviTranslate_regular F B hv x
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
  have hm' : (H₁ z : ℂ)⁻¹ * ((HeckeCharacter.normPower F s₀).adelicDeterminant R
      ((P).leviEmbedding (Adeles F) z) : ℂ) = (H₀ (pair z) : ℂ)⁻¹ :=
    inv_leviHalfCharacter_mul_restrictionNormPower hm j h z
  rw [show τ = (B).adjacentSwap j h from rfl,
    datumPermutationOperator_adjacent_compact F B j h (r := m i₀) (t := m i₁)
    rfl rfl hcont hu k' s, hr, adjacentOuterSection_leviIntegral, ← mul_assoc (H₁ z : ℂ)⁻¹, hm']
  unfold f
  rw [hx, map_mul H₀, Units.val_mul, mul_inv_rev, mul_assoc, mul_left_comm]
  rfl

variable [CompactSpace (AdeleQuotient F)]

/-- Pass the normalized two-block identity to each adelic evaluation. -/
theorem hasClearedSwap_of_outer_origin {T : ∀ i, CuspidalOperatorRealization F (m i)}
    {φ : AdelicGL F N → ℂ} (hT : ∀ i, IsTrivialOnSplitCentre (T i))
    (hφ : IsCuspidalDatumSection m hm T φ) (hc : HasCommonDatumClass F T)
    (hψ : ∀ M : FullLevi F B, M i₀ = 1 → M i₁ = 1 → ∀ l : standardCompact F N,
      HasBlockSwapLeviOrigin (m i₀) (m i₁) (adjacentOuterSection hm j h M φ l)) :
    HasClearedSwap F n m hm i₀ i₁ (φ ∘ adelicHomeomorph F N) := by
  intro p
  have he : (B).permute (τ).symm = B := shape_eq (hd := hm) (w := τ)
    (fun i => congrArg PositiveRankCuspidalClass.rankIndex (hc ((τ) i) i))
  have hv := DatumGramContour.mem_datumAutomorphicSpace hT hφ
  obtain ⟨x,Y,k',c,hc',hXY,hin,hout⟩ := exists_normalizedCompact F B τ he hv p
  let l : standardCompact F N := ⟨adelicEquiv F N k'.val, k'.property⟩
  obtain ⟨M,z,z',h₀,h₁,hx,hy,hz,hz'⟩ := separate_reordered hm j h hXY
  obtain ⟨f,hf,hf₀,A,hA⟩ := hψ M h₀ h₁ l z z' hz hz'
  let b := (H₀ M : ℂ)⁻¹
  refine ⟨fun t => c⁻¹ * (b * f t),
    fun t ht => analyticAt_const.mul (analyticAt_const.mul (hf t ht)), ?_, A, fun s hs => ?_⟩
  · rw [hy, outer_input hm j h] at hin
    dsimp only
    rw [hf₀]
    exact (congrArg (c⁻¹ * ·) hin.symm).trans (inv_mul_cancel_left₀ hc' _)
  · have ha := hA (s i₀ - s i₁) (by rwa [Complex.sub_re])
    have ho := (hout s).trans (outer_output hm j h hv x k' M z hx s)
    dsimp only
    rw [ha, mul_left_comm b]
    refine (congrArg (fun y => c⁻¹ * ((s i₀ - s i₁ - 1) * y)) ho.symm).trans ?_
    dsimp only
    rw [mul_left_comm (s i₀ - s i₁ - 1), inv_mul_cancel_left₀ hc']
    rfl

/-- A two-block hypothesis for split-trivial realizations of the same
cuspidal class suffices for the sign in every number of blocks. -/
theorem hasOriginSign_of_levi_origin
    (hs : ∀ (r t : ℕ) (U : CuspidalOperatorRealization F r) (V : CuspidalOperatorRealization F t),
      IsTrivialOnSplitCentre U → IsTrivialOnSplitCentre V →
      (⟨r, U.isoClass⟩ : PositiveRankCuspidalClass F) = ⟨t, V.isoClass⟩ →
      ∀ ψ, IsSection U (dualRealization V) ψ → HasBlockSwapLeviOrigin r t ψ) :
    HasOriginSign F n m hm i₀ i₁ := by
  apply hasOriginSign_of_cleared (show i₀ < i₁ from Nat.lt_succ_self _)
  intro T hT hc v hv
  have ht := hasClearedSwap_of_outer_origin hm j h hT hv hc (fun M h₀ h₁ l =>
    hs _ _ _ _ (hT i₀) (hT i₁) (hc i₀ i₁) _
      (adjacentOuterSection_isSection hm j h M h₀ h₁ l (T := T) hv))
  have he : (v ∘ (adelicHomeomorph F N).symm) ∘ adelicHomeomorph F N = v :=
    funext fun p => congrArg v ((adelicHomeomorph F N).symm_apply_apply p)
  rwa [he] at ht

end Langlands.Global.GeneralLinearResidual
