import Langlands.Global.AdelicIntertwiningLineContinuation
import Langlands.Global.GeneralLinearBlockWeylConjugation
import Langlands.Global.GeneralLinearResidualBlockSwapStandardIntegral
import Langlands.Global.Factors.CuspidalPairEisensteinLineContinuation
import Langlands.Global.AdelicEisensteinParabolicRangeTransport

/-! # Meromorphic continuation of the ordinary two-block swap on its spectral line -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Global.GeneralLinearResidual

open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open Langlands.GeneralLinear (BlockShape twoBlockWeight twoBlockWeight_inl twoBlockWeight_inr)
open Langlands.Automorphic.GroupSchemeFunctions
open Automorphic (CuspidalOperatorRealization blockSwap)
open AdelicGroupPoints GeneralLinearGroupPoints AdelicBlockEisensteinGeometry
open CuspidalPairEisenstein AdelicBlockParabolic

/-- The two-block target of the swap, with block sizes `t + 1`, `r + 1`
and the same total rank as the source. -/
def blockSwapTargetShape (r t : ℕ) : BlockShape (r + t + 2) :=
  (blockShape t r).rankCast (by omega)

private theorem blockShapeWeight_twoBlocks_rankCast {a b d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = d) (x : Fin d) :
    blockShapeWeight ((Shahidi.twoBlocks a b ha hb).rankCast hab) x = twoBlockWeight hab x - 1 := by
  let B := (Shahidi.twoBlocks a b ha hb).rankCast hab
  let e := finSumFinEquiv.trans (finCongr hab)
  have h₀ (i : Fin a) : B.index (0 : Fin 2) i = e (Sum.inl i) := by
    apply Fin.ext
    change ((Shahidi.twoBlocks a b ha hb).index (0 : Fin 2) i).val = i.val
    rw [Shahidi.twoBlocks_index_first]
    rfl
  have h₁ (i : Fin b) : B.index (1 : Fin 2) i = e (Sum.inr i) := by
    apply Fin.ext
    change ((Shahidi.twoBlocks a b ha hb).index (1 : Fin 2) i).val = a + i.val
    rw [Shahidi.twoBlocks_index_second]
    rfl
  obtain ⟨i, rfl⟩ := e.surjective x
  rcases i with i | i
  · rw [twoBlockWeight_inl, ← h₀ i, blockShapeWeight_index]
    simp
  · rw [twoBlockWeight_inr, ← h₁ i, blockShapeWeight_index]
    simp
    rfl

variable (F : Type u) [Field F] [NumberField F] (r t : ℕ)

local notation "N" => (r + t + 2)
local notation "B" => blockShape r t
local notation "C" => blockSwapTargetShape r t
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin N) 𝕜
local notation "P" => blockParabolicScheme (Fin N) 𝕜 (blockShapeWeight B)
local notation "Q" => blockParabolicScheme (Fin N) 𝕜 (blockShapeWeight C)
local notation "p" => blockParabolicHom (Fin N) 𝕜 (blockShapeWeight B)
local notation "q" => blockParabolicHom (Fin N) 𝕜 (blockShapeWeight C)
local notation "w" => blockSwapPoint (F := F) (hab_blockSwap r t)
local notation "l'" => blockLeviInclusion F C
local notation "iV" => blockUnipotentInclusion F C
local notation "π'" => blockLimitHom (Fin N) 𝕜 (blockShapeWeight C)
local notation "D" => blockRootData F B

private local instance (d : ℕ) : IsAffine (groupScheme (Fin d) 𝕜).X.left :=
  isAffine_groupScheme (Fin d) 𝕜

private local instance (d : ℕ) : IsAffineHom (groupScheme (Fin d) 𝕜).X.hom :=
  isAffineHom_groupScheme (n := Fin d) (R := 𝕜)

private local instance (d : ℕ) : Smooth (groupScheme (Fin d) 𝕜).X.hom :=
  smoothStatement (Fin d) 𝕜

private local instance (d : ℕ) : LocallyOfFiniteType (groupScheme (Fin d) 𝕜).X.hom :=
  inferInstance

private local instance (d : ℕ) (E : BlockShape d) :
    IsAffine (blockParabolicScheme (Fin d) 𝕜 (blockShapeWeight E)).X.left :=
  blockParabolic_isAffine F E

private local instance (d : ℕ) (E : BlockShape d) :
    IsClosedImmersion (blockParabolicHom (Fin d) 𝕜 (blockShapeWeight E)).hom.hom.left :=
  isClosedSubgroup_blockParabolicHom (Fin d) 𝕜 (blockShapeWeight E)

private local instance (d : ℕ) (v : Fin d → ℤ) :
    IsClosedImmersion (blockUnipotentHom (Fin d) 𝕜 v).hom.hom.left :=
  isClosedSubgroup_blockUnipotentHom (Fin d) 𝕜 v

private local instance (d : ℕ) (v : Fin d → ℤ) :
    IsAffine (blockUnipotentScheme (Fin d) 𝕜 v).X.left :=
  letI : IsAffineHom (blockUnipotentScheme (Fin d) 𝕜 v).X.hom :=
    (isClosedSubgroup_blockUnipotentHom (Fin d) 𝕜 v).isAffineHom
  isAffine_of_isAffineHom (blockUnipotentScheme (Fin d) 𝕜 v).X.hom

private local instance : Mono (D).root.data.i.hom.hom.left := (D).torus_mono
private local instance : Mono (CommGroupScheme.groupHom (D).root.data.f).hom.hom.left :=
  (D).factor_mono
private local instance : Fintype (relativeWeylGroup (D).root.data.i) :=
  @Fintype.ofFinite _ (D).finite_weylGroup

private theorem blockSwap_source_weight (x : Fin N) :
    blockShapeWeight B x = twoBlockWeight (hab_blockSwap r t) x - 1 :=
  blockShapeWeight_twoBlocks_rankCast _ _ _ _

private theorem blockSwap_target_weight (x : Fin N) :
    blockShapeWeight C x = twoBlockWeight (hba_blockSwap r t) x - 1 := by
  let X := Shahidi.twoBlocks (t + 1) (r + 1) (Nat.succ_pos t) (Nat.succ_pos r)
  have hcast : blockSwapTargetShape r t = X.rankCast (hba_blockSwap r t) := rfl
  rw [hcast]
  exact blockShapeWeight_twoBlocks_rankCast _ _ _ _

private theorem blockSwap_same_levi_partition (i j : Fin N) :
    blockShapeWeight B (blockSwap (hab_blockSwap r t) i) =
        blockShapeWeight B (blockSwap (hab_blockSwap r t) j) ↔
      blockShapeWeight C i = blockShapeWeight C j := by
  have h (x : Fin N) :
      twoBlockWeight (hba_blockSwap r t) x =
        1 - twoBlockWeight (hab_blockSwap r t) (blockSwap (hab_blockSwap r t) x) := by
    have he := twoBlockWeight_blockSwap_inv (hab_blockSwap r t) (hba_blockSwap r t)
      (blockSwap (hab_blockSwap r t) x)
    change twoBlockWeight (hba_blockSwap r t)
      ((blockSwap (hab_blockSwap r t)).symm (blockSwap (hab_blockSwap r t) x)) = _ at he
    rwa [Equiv.symm_apply_apply] at he
  rw [blockSwap_source_weight, blockSwap_source_weight, blockSwap_target_weight,
    blockSwap_target_weight, h i, h j]
  omega

omit [NumberField F] in
private theorem blockSwapTargetRadical_range :
    SubgroupFunctor.range (iV ≫ q) =
      SubgroupFunctor.range (blockUnipotentHom (Fin N) 𝕜 (twoBlockWeight (hba_blockSwap r t))) := by
  rw [blockUnipotentInclusion_comp, (isRepresentedBy_blockUnipotent (Fin N) 𝕜 _).2,
    (isRepresentedBy_blockUnipotent (Fin N) 𝕜 _).2]
  apply le_antisymm <;> apply blockUnipotent_le_of_le
  · intro i j hij
    rw [blockSwap_target_weight, blockSwap_target_weight]
    omega
  · intro i j hij
    rw [blockSwap_target_weight, blockSwap_target_weight] at hij
    omega

set_option maxHeartbeats 1500000 in
/-- At a standard compact point of `GL_{r+t+2}`, the ordinary two-block integral
of a cuspidal-pair section has meromorphic continuation on the line `z λ₁`. -/
theorem exists_meromorphic_blockSwapStandardIntegral
    [CompactSpace (AdeleQuotient F)] {T : CuspidalOperatorRealization F r}
    {T' : CuspidalOperatorRealization F t} {φ : AdelicGL F N → ℂ}
    (hφ : IsSection T T' φ) :
    ∃ σ : ℝ, ∀ g ∈ standardCompactPoints F N, ∃ Mline : ℂ → ℂ, Meromorphic Mline ∧
      ∀ z : ℂ, σ < z.re →
        Mline z = blockSwapStandardIntegral F r t (blockSwapSchemeSection F r t φ)
          (z • lineParameter F r t) g := by
  have hG := isConnectedReductive_generalLinear F (Fin N)
  have hs := hG.smoothDimension_spec
  have hcalc := adelicDifferentialCommutator_of_smooth F G hs
  have hrho : IsClosedSubgroup (MatrixRepresentation.standard (Fin N) 𝕜) := by
    change IsClosedImmersion (𝟙 (G).X.left)
    infer_instance
  let c := (blockLeviIsoOfPermutation 𝕜 (blockSwap_same_levi_partition r t)).hom
  have hw : IsWeylConjugation p (blockLeviInclusion F B) q l' w c :=
    isWeylConjugation_of_blockPermutation F B C (blockSwap_same_levi_partition r t)
  have hπ : l' ≫ π' = 𝟙 _ := by
    have hl : l' = blockLeviToParabolic (Fin N) 𝕜 (blockShapeWeight C) := by
      apply (isRepresentedBy_blockParabolic (Fin N) 𝕜 (blockShapeWeight C)).hom_ext
      rw [blockLeviInclusion_comp, blockLeviToParabolic_comp]
    rw [hl]
    exact blockLeviToParabolic_comp_blockLimitHom _ _ _
  have hmul := Dynamic.isIso_subgroupMultiplication
    (isRepresentedBy_parabolic_diagonalCocharacter (Fin N) 𝕜 (blockShapeWeight C))
    (isRepresentedBy_centralizer_diagonalCocharacter (Fin N) 𝕜 (blockShapeWeight C))
    (isRepresentedBy_unipotent_diagonalCocharacter (Fin N) 𝕜 (blockShapeWeight C))
    l' iV (blockLeviInclusion_comp F C) (blockUnipotentInclusion_comp F C)
  have hclosed : IsClosedImmersion (iV ≫ q).hom.hom.left := by
    rw [blockUnipotentInclusion_comp]
    infer_instance
  let hKP := isIwasawaCompact_blockParabolic F B
  let hKQ := isIwasawaCompact_blockParabolic F C
  have hline : IsTransverseRegularParameterLine (D).root (D).splitComponent (D).splitTorus
      (lineParameter F r t) :=
    ⟨fun β hβ => rootFunctional_lineParameter_ne_zero F r t hβ,
      exists_isRegularParameter_lineParameter F r t⟩
  obtain ⟨σ, hσ⟩ := exists_meromorphic_intertwiningOperator_on_line (D).root
    (D).splitComponent (D).splitTorus q iV l' π' w c hG
    (blockUnipotentInclusion_isLeviGeometricUnipotentRadical F B)
    (blockParabolic_isParabolicSubgroup F C)
    (blockUnipotentInclusion_isLeviGeometricUnipotentRadical F C)
    (blockLeviInclusion_isRationalLeviSubgroup F C) hmul hπ hw hKP hKQ
    (MatrixRepresentation.standard (Fin N) 𝕜) hs hcalc (blockSwapSchemeSection F r t φ)
    (standardCompactPoints_isMaximalCompact F N) hrho
    (isAutomorphicFunctionOn_of_isSection hφ hs hcalc) (lineParameter F r t) hline
  refine ⟨σ, fun g hg => ?_⟩
  obtain ⟨Mline, hM, hEq⟩ := hσ g
  refine ⟨Mline, hM, fun z hz => ?_⟩
  rw [hEq z hz, IsIwasawaCompact.intertwiningOperator]
  have hheight : ∀ lam, hKQ.heightPower lam g = 1 := by
    intro lam
    simp [IsIwasawaCompact.heightPower, hKQ.height_of_mem hg]
  rw [hheight, one_mul, blockSwapStandardIntegral]
  exact hKP.intertwiningIntegral_eq_of_range_eq_of_twist hKP
    (blockUnipotentInclusion F B) (blockUnipotentInclusion F B) (iV ≫ q)
    (blockUnipotentHom (Fin N) 𝕜 (twoBlockWeight (hba_blockSwap r t)))
    rfl (blockSwapTargetRadical_range F r t) w (blockSwapSchemeSection F r t φ)
    (z • lineParameter F r t) (z • lineParameter F r t) rfl g

end Langlands.Global.GeneralLinearResidual
