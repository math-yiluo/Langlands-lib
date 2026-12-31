import Langlands.Global.GeneralLinearResidualDatumLeviOrigin

/-! # Recovering the two-block Levi value from the standard pointwise value -/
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

variable (F : Type) [Field F] [NumberField F] (r : ℕ)

local notation "N" => (r + r + 2)
local notation "B" => blockShape r r
local notation "C" => blockSwapTargetShape r r
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin N) 𝕜
local notation "A" => AdelicGroupPoints F G
local notation "fam" => family F N
local notation "I" => blockIndex F N B
local notation "J" => blockIndex F N C
local notation "O" => blockSwapIntertwiningOperatorOnLine F r r

private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin N) 𝕜
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin N) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin N) 𝕜
private local instance : LocallyOfFiniteType (G).X.hom := inferInstance
private local instance : Mono (fam).i.hom.hom.left := (fam).maximalSplit.isSplitSubtorus.mono
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

attribute [local instance] squareTwistParabolicAffine squareTwistParabolicFiniteType
  squareTwistLeviAffine squareTwistLeviFiniteType

open AdelicBlockParabolic
local notation "w" => blockSwapPoint (F := F) (hab_blockSwap r r)
open GeneralLinearGroupPoints GeneralLinearStandardFamily
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
open AdelicBlockDeterminantCharacter AdelicBlockScalarSections
open Automorphic (blockSwap CuspidalOperatorRealization)
open CuspidalPairPoles (IsTrivialOnSplitCentre)
local notation "τ" => Equiv.symm (blockSwap (hab_blockSwap r r))
local notation "i₀" => (0 : Fin 2)
local notation "i₁" => (1 : Fin 2)
local notation "H₀" => leviHalfCharacter F B

/-- Value at zero of the ordinary point integral, after clearing the
possible simple pole at one. -/
def HasBlockSwapPointOrigin (φ : AdelicGL F N → ℂ) : Prop :=
  ∀ g : A, ∃ f : ℂ → ℂ, (∀ s : ℂ, 0 ≤ s.re → AnalyticAt ℂ f s) ∧
    f 0 = blockSwapSchemeSection F r r φ g ∧ ∃ a : ℝ, ∀ s : ℂ, a < s.re →
      f s = (s - 1) * blockSwapPointIntegral F r r φ g s

private theorem swap_first (i : Fin (r + 1)) :
    τ ((B).index i₀ i) = (B).index i₁ i := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  rw [blockSwap_eq_openCellPermutation, openCellPermutation_val,
    blockShape_index_val, blockShape_index_val]
  simp [show (B).length = 2 from rfl]
  omega

private theorem swap_second (i : Fin (r + 1)) :
    τ ((B).index i₁ i) = (B).index i₀ i := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  rw [blockSwap_eq_openCellPermutation, openCellPermutation_val,
    blockShape_index_val, blockShape_index_val]
  simp [i.isLt, show (B).length = 2 from rfl]

private theorem swap_source {c : (fam).M J ⟶ (fam).M I}
    (hw : IsWeylConjugation ((fam).p I) ((fam).l I) ((fam).p J) ((fam).l J) w c)
    (x : AdelicGroupPoints F ((fam).M J)) {z z' : FullLevi F B}
    (hz' : leviPointsHom C x = z') (h₀ : HEq (z i₁) (z' i₀)) (h₁ : HEq (z i₀) (z' i₁)) :
    leviPointsHom B (AdelicGroupPoints.map F ((fam).M J) ((fam).M I) c x) = z := by
  let m := AdelicGroupPoints.map F ((fam).M J) ((fam).M I) c x
  have he : (B).leviEmbedding (Adeles F) (leviPointsHom B m) =
      permGL (Adeles F) (τ).symm * (B).leviEmbedding (Adeles F) z' *
        (permGL (Adeles F) (τ).symm)⁻¹ := by
    rw [← hz']
    change _ = _ * (C).leviEmbedding (Adeles F) (leviPointsHom C x) * _
    rw [leviEmbedding_leviPointsHom, leviEmbedding_leviPointsHom,
      map_comp_apply_of_hom, map_comp_apply_of_hom, hw.adelic_comp_eq, map_mul, map_mul, map_inv]
    have hp : adelicHomeomorph F N (innerAdelicPoint F G w) = permGL (Adeles F) τ :=
      adelicHomeomorph_innerAdelicPoint_permPoint N τ
    rw [hp]
    rfl
  change leviPointsHom B m = z
  funext i
  change Fin 2 at i
  fin_cases i
  · change leviPointsHom B m i₀ = z i₀
    rw [eq_of_heq h₁]
    apply Units.ext
    ext a b
    rw [← (B).leviEmbedding_apply_same (Adeles F), he, permGL_symm_conj_apply,
      swap_first,swap_first,(B).leviEmbedding_apply_same]
  · change leviPointsHom B m i₁ = z i₁
    rw [eq_of_heq h₀]
    apply Units.ext
    ext a b
    rw [← (B).leviEmbedding_apply_same (Adeles F), he, permGL_symm_conj_apply,
      swap_second,swap_second,(B).leviEmbedding_apply_same]

variable [CompactSpace (AdeleQuotient F)] {U V : CuspidalOperatorRealization F r}

/-- In the equal-rank case the normalized Levi integral is the standard
operator evaluated at the exchanged tuple, times its inverse half character. -/
theorem exists_blockSwap_normalizedLevi_eq {φ : AdelicGL F N → ℂ} (hφ : IsSection U V φ)
    {z z' : FullLevi F B} (h₀ : HEq (z i₁) (z' i₀)) (h₁ : HEq (z i₀) (z' i₁)) :
    ∃ g : A, adelicHomeomorph F N g = (B).leviEmbedding (Adeles F) z' ∧
      ∀ s : ℂ, (H₀ z : ℂ)⁻¹ * blockSwapLeviIntegral F r r φ z s =
        (H₀ z' : ℂ)⁻¹ * O φ s g := by
  let hK := isIwasawaCompact_p_blockIndex F N B
  let hK' := isIwasawaCompact_p_blockIndex F N C
  have hU := (fam).isUnipotentRadical I
  have hV := (fam).isUnipotentRadical J
  let : Smooth ((fam).U J).X.hom := hV.1.smooth
  let : LocallyOfFiniteType ((fam).U J).X.hom := inferInstance
  obtain ⟨c, ret, hw, hret, hop⟩ := exists_blockSwapIntertwiningOperatorOnLine_eq_family F r r
  obtain ⟨x, hx⟩ := surjective_leviPointsHom (F := F) C z'
  have hm := swap_source F r hw x hx h₀ h₁
  let y := AdelicGroupPoints.map F ((fam).M J) ((fam).P I) (c ≫ (fam).l I) x
  let y' := AdelicGroupPoints.map F ((fam).M J) ((fam).P J) ((fam).l J) x
  let g := AdelicGroupPoints.map F ((fam).P J) G ((fam).p J) y'
  let ψ := fun u => φ ((B).leviEmbedding (Adeles F) z * u)
  have hψ : blockSwapSchemeSection F r r ψ = fun u => blockSwapSchemeSection F r r φ
      (AdelicGroupPoints.map F ((fam).P I) G ((fam).p I) y * u) := by
    funext u
    dsimp only [blockSwapSchemeSection, ψ, y]
    rw [map_mul, map_comp_apply_of_hom, ← map_comp_apply_of_hom,
      ← leviEmbedding_leviPointsHom B, hm]
  have hv := isAutomorphicOn_blockSwapSchemeSection F r r hφ
    (isConnectedReductive_generalLinear F (Fin N)).smoothDimension_spec
  have hu : IsLeftInvariantUnder F G (parabolicUnipotentImage F ((fam).p I) ((fam).iU I))
      (blockSwapSchemeSection F r r φ) := fun u h => hv.1 u (Subgroup.mem_sup_left h)
  refine ⟨g, ?_, fun s => ?_⟩
  · rw [← hx]
    change _ = (C).leviEmbedding (Adeles F) (leviPointsHom C x)
    rw [leviEmbedding_leviPointsHom, map_comp_apply_of_hom]
  have he := hK.intertwiningOperator_levi_mul hK' intertwiningStabilizerModulus
    (fam).connectedReductive ((fam).isCompatible I).parabolic hU ((fam).isCompatible I).levi
    ((fam).isCompatible J).parabolic hV ((fam).isCompatible J).levi hw hret hv.2.1.1 hu
    (s • blockSwapLineFamilyParameter F r r) x 1
  have ha : (H₀ z : ℂ)⁻¹ = parameterPower F ((fam).P I) (-halfModulusParameter F ((fam).P I)) y := by
    unfold y
    rw [map_comp_apply_of_hom, parameterPower_neg, datumHalfModulus, hm]
  have hb : (H₀ z' : ℂ)⁻¹ = parameterPower F ((fam).P J) (-halfModulusParameter F ((fam).P J)) y' := by
    unfold y'
    rw [parameterPower_neg, datumHalfModulus, hx]
    rfl
  change _ * blockSwapPointIntegral F r r ψ 1 s = _
  rw [ha,hb,blockSwapPointIntegral_one,← hop ψ,hψ,← hop φ]
  rw [mul_one, mul_assoc] at he
  exact he.symm

variable {F r}

/-- The inverse of the target height factor and the inverse half character
transfer a cleared point integral to the normalized Levi slice. -/
theorem HasBlockSwapPointOrigin.levi {φ : AdelicGL F N → ℂ} (hφ : IsSection U V φ)
    (H : HasBlockSwapPointOrigin F r φ) : HasBlockSwapLeviOrigin r r φ := by
  intro z z' h₀ h₁
  obtain ⟨g, hg, he⟩ := exists_blockSwap_normalizedLevi_eq F r hφ h₀ h₁
  obtain ⟨f, hf, hf₀, a, ha⟩ := H g
  refine ⟨fun s => (H₀ z' : ℂ)⁻¹ *
    (Complex.exp (-(s * blockSwapLineTargetHeight F r r g)) * f s), ?_, ?_, a, ?_⟩
  · intro s hs
    exact analyticAt_const.mul
      (((analyticAt_id.mul analyticAt_const).neg.cexp).mul (hf s hs))
  · dsimp only [blockSwapSchemeSection, normalizedSlice] at hf₀ ⊢
    rw [zero_mul, neg_zero, Complex.exp_zero, one_mul, hf₀, hg, Subgroup.coe_one, mul_one]
  · intro s hs
    dsimp only
    rw [ha s hs, he, blockSwapIntertwiningOperatorOnLine_eq_exp_mul, blockSwapPointIntegral]
    ring

open Automorphic (PositiveRankCuspidalClass)

/-- A pointwise identity for two equal-rank equivalent split-trivial
cuspidal realizations suffices for every adjacent sign. -/
theorem hasOriginSign_of_point_origin {k n : ℕ} {m : Fin k → ℕ}
    (hm : ∑ i, (m i + 1) = n + 1) (j : ℕ) (h : j + 1 < k)
    (hs : ∀ (t : ℕ) (T T' : CuspidalOperatorRealization F t),
      IsTrivialOnSplitCentre T → IsTrivialOnSplitCentre T' → T.isoClass = T'.isoClass →
      ∀ ψ, IsSection T (dualRealization T') ψ → HasBlockSwapPointOrigin F t ψ) :
    HasOriginSign F n m hm ⟨j, Nat.lt_of_succ_lt h⟩ ⟨j + 1, h⟩ := by
  apply hasOriginSign_of_levi_origin hm j h
  intro a b T T' hT hT' hc ψ hψ
  have he : a = b := congrArg PositiveRankCuspidalClass.rankIndex hc
  subst b
  exact HasBlockSwapPointOrigin.levi hψ (hs a T T' hT hT'
    (PositiveRankCuspidalClass.ofFixedRank_injective a hc) ψ hψ)

end Langlands.Global.GeneralLinearResidual
