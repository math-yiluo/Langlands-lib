import Langlands.Global.GeneralLinearResidualDatumCompactReduction
import Langlands.Global.GeneralLinearAdjacentSwapStandard

/-! # Adjacent values on the standard two-block line -/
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

open Langlands.GeneralLinear (BlockShape)
variable (F : Type) [Field F] [NumberField F] {n : ℕ} (B : BlockShape n)
local notation "fam" => family F n
local notation "J" => blockIndex F n B
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin n) 𝕜
private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin n) 𝕜
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin n) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin n) 𝕜
private local instance : LocallyOfFiniteType (G).X.hom := inferInstance
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
local notation "Ad" => AdelicGroupPoints F G
local notation "K₀" => standardCompactPoints F n
local notation "M₀" => AdelicGroupPoints F (StandardParabolicFamily.M (fam) J)
local notation "U₀" => parabolicUnipotentImage F (StandardParabolicFamily.p (fam) J) (StandardParabolicFamily.iU (fam) J)
open GeneralLinearIntertwiningLevi AdelicBlockScalarSections CuspidalPairEisenstein
open GeneralLinearBlockSemidirect
private local instance (d : ℕ) (D : BlockShape d) :
    IsAffine (blockParabolicScheme (Fin d) 𝕜 (blockShapeWeight D)).X.left :=
  blockParabolic_isAffine F D
private local instance (d : ℕ) (v : Fin d → ℤ) :
    IsClosedImmersion (blockParabolicHom (Fin d) 𝕜 v).hom.hom.left :=
  isClosedSubgroup_blockParabolicHom (Fin d) 𝕜 v

variable (j : ℕ) (h : j + 1 < B.length) {r t : ℕ}
local notation "i₀" => Fin.mk j (Nat.lt_of_succ_lt h)
local notation "i₁" => Fin.mk (j + 1) h
local notation "τ" => B.adjacentSwap j h
local notation "D" => B.permute τ
local notation "I'" => blockIndex F n D
local notation "H" => groupScheme (Fin (r + t + 2)) 𝕜
variable (hr : B.size ⟨j, Nat.lt_of_succ_lt h⟩ = r + 1) (ht : B.size ⟨j + 1, h⟩ = t + 1)

/-- Restriction along the merged block, followed on the right by the compact point. -/
def adjacentDatumRestriction (v : Ad → ℂ) (k : K₀) : AdelicGroupPoints F H → ℂ :=
  fun x => v (adjacentMergeBlockEmbedding F D j h
    (rankTransport F (adjacentSwap_merged_size_eq B j h hr ht) x) * k.val)

/-- At a compact point the adjacent operator is a standard two-block integral
at the identity, with the single parameter difference as line coordinate. -/
theorem datumPermutationOperator_adjacent_compact {v : Ad → ℂ} (hv : Continuous v)
    (hu : IsLeftInvariantUnder F G U₀ v) (k : K₀) (s : Fin B.length → ℂ) :
    datumPermutationOperator F B τ v s k.val =
      blockSwapStandardIntegral F r t (adjacentDatumRestriction F B j h hr ht v k)
        ((s i₀ - s i₁) • lineParameter F r t) 1 := by
  let u := (fam).iU J ≫ (parabolicIso F B).hom
  let y := (fam).iU I' ≫ (fam).p I'
  let p := blockParabolicHom (Fin n) 𝕜 (blockShapeWeight B)
  have he : u ≫ p = (fam).iU J ≫ (fam).p J := by
    simp only [u, p, Category.assoc, parabolicIso_hom_comp]
  have hU : SubgroupFunctor.range (u ≫ p) = blockUnipotent (Fin n) 𝕜 (blockShapeWeight B) := by
    rw [he, range_iU_comp_p_blockIndex, blockUnipotent_blockShapeWeight]
  have hV : SubgroupFunctor.range y = blockUnipotent (Fin n) 𝕜 (blockShapeWeight D) := by
    unfold y
    rw [range_iU_comp_p_blockIndex, blockUnipotent_blockShapeWeight]
  have hvinv : IsLeftInvariantUnder F G (parabolicUnipotentImage F p u) v := by
    unfold parabolicUnipotentImage
    rw [he]
    exact hu
  have heq := intertwiningIntegral_adjacentSwap_eq_blockSwapStandardIntegral B j h u y hU hV
    ((fam).isUnipotentRadical J).1.isUnipotent hvinv hv s hr ht k.property
  let hK := isIwasawaCompact_p F n J
  let hB := isIwasawaCompact_blockParabolic F B
  have hTw := hB.parameterTwist_restrict_of_comp_eq hK (parabolicIso F B).hom
    (parabolicIso_hom_comp F B) v (determinantParameter F B s)
  have hcomp := hK.intertwiningIntegral_eq_of_range_eq_of_twist hB ((fam).iU J) u y y
    (congrArg SubgroupFunctor.range he.symm) rfl (datumBlockNormalizer B F τ).val v
    (datumBlockParameter F B s) (determinantParameter F B s) hTw.symm k.val
  unfold datumPermutationOperator IsIwasawaCompact.intertwiningOperator
  rw [IsIwasawaCompact.heightPower, IsIwasawaCompact.height_of_mem _ k.property,
    map_zero, Complex.exp_zero, one_mul]
  exact hcomp.trans heq

/-- Sufficient one-variable estimates for all evaluations of a single
adjacent operator on an automorphic input. -/
theorem HasAdjacentValue.of_blockSwap {v : Ad → ℂ} (hv : v ∈ datumAutomorphicSpace F B)
    {cond : Prop} (hc : ∀ (m : M₀) (k : K₀), HasPairClearing (fun z : ℂ =>
      blockSwapStandardIntegral F r t (adjacentDatumRestriction F B j h hr ht
        (datumLeviTranslate F B m v) k) (z • lineParameter F r t) 1) cond)
    (p : Ad) : HasAdjacentValue F B i₀ i₁ cond v p := by
  refine HasAdjacentValue.of_compact F B hv (fun m k => ?_) p
  obtain ⟨hcont, hu⟩ := datumLeviTranslate_regular F B hv m
  exact ⟨_, 0, hc m k, fun s _ => datumPermutationOperator_adjacent_compact F B j h hr ht hcont hu k s⟩

/-- The actual operator depends only on the difference, at every output point. -/
theorem datumPermutationOperator_adjacent_congr {v : Ad → ℂ} (hv : v ∈ datumAutomorphicSpace F B)
    {s s' : Fin B.length → ℂ} (hs : s i₀ - s i₁ = s' i₀ - s' i₁) :
    datumPermutationOperator F B τ v s = datumPermutationOperator F B τ v s' := by
  funext p
  obtain ⟨m, k, c, _, he⟩ := exists_datumPermutationOperator_compact F B τ hv p
  obtain ⟨hc, hu⟩ := datumLeviTranslate_regular F B hv m
  have h₀ : B.size i₀ = B.size i₀ - 1 + 1 := (Nat.sub_add_cancel (B.positive i₀)).symm
  have h₁ : B.size i₁ = B.size i₁ - 1 + 1 := (Nat.sub_add_cancel (B.positive i₁)).symm
  have hline := datumPermutationOperator_adjacent_compact F B j h h₀ h₁ hc hu k
  rw [he s, he s', hline s, hline s', hs]

end Langlands.Global.GeneralLinearResidual
