import Langlands.Global.GeneralLinearIntertwiningLeviReduction
import Langlands.Group.GL.AdjacentMergeShape
import Langlands.Global.AdelicBlockEisensteinRoots

/-! # Levi reduction of an adjacent block swap

For a block shape `B` of `GL_N` and the transposition `s = B.adjacentSwap j h` of the blocks `j`
and `j + 1`, the target shape is `C = B.permute s` and the coordinate permutation is
`B.blockPermutation s`. The weight of `C.adjacentMerge j h`, in which the blocks `j` and `j + 1`
of `C` are merged, is the coarser weight of `LeviReductionWeights`. The elementary intertwining
integral of `s` is therefore an integral over the Levi part `adjacentSwapLevi`. See the paired
Markdown. -/

set_option autoImplicit false

universe u

namespace Langlands.Global.GeneralLinearIntertwiningLevi

open Langlands.GeneralLinear (BlockShape)
open Langlands.GroupScheme.GeneralLinear (blockShapeWeight blockShapeWeight_index exists_eq_index
  leviUnipotent groupScheme)

variable {N : ℕ} (B : BlockShape N)

private theorem adjacentSwap_val' (j : ℕ) (h : j + 1 < B.length) (i : Fin B.length) :
    ((B.adjacentSwap j h i : Fin B.length) : ℕ) =
      if (i : ℕ) = j then j + 1 else if (i : ℕ) = j + 1 then j else (i : ℕ) := by
  unfold BlockShape.adjacentSwap
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2 h3 h4 h5 h6 <;> simp_all [Fin.ext_iff]

/-- `B.adjacentSwap j h` evaluated at a block index of the permuted shape
`B.permute (B.adjacentSwap j h)`, which has the same block indices. -/
theorem adjacentSwap_val_permute (j : ℕ) (h : j + 1 < B.length)
    (i : Fin (B.permute (B.adjacentSwap j h)).length) :
    ((B.adjacentSwap j h i : Fin B.length) : ℕ) =
      if (i : ℕ) = j then j + 1 else if (i : ℕ) = j + 1 then j else (i : ℕ) :=
  adjacentSwap_val' B j h i

/-- The weight of the merged shape at the coordinate `(i, a)` of `B`: `-i` for `i ≤ j` and
`-(i - 1)` for `j < i`. -/
theorem blockShapeWeight_adjacentMerge_index (j : ℕ) (h : j + 1 < B.length) (i : Fin B.length)
    (a : Fin (B.size i)) :
    blockShapeWeight (B.adjacentMerge j h) (B.index i a) =
      -((i : ℕ) : ℤ) + if j < (i : ℕ) then 1 else 0 := by
  have hb := B.blockIndex_adjacentMerge_index j h i a
  change ((B.adjacentMerge j h).indexEquiv.symm (B.index i a)).1 = _ at hb
  change -((((B.adjacentMerge j h).indexEquiv.symm (B.index i a)).1 : ℕ) : ℤ) = _
  rw [hb, BlockShape.adjacentCollapse_val]
  split_ifs <;> omega

/-- The source weight of the coordinate in target position `(i, a)` of `B.permute e`. -/
theorem blockShapeWeight_blockPermutation_symm (e : Equiv.Perm (Fin B.length))
    (i : Fin B.length) (a : Fin ((B.permute e).size i)) :
    blockShapeWeight B ((B.blockPermutation e).symm ((B.permute e).index i a)) =
      -((e i : ℕ) : ℤ) := by
  have h : (B.blockPermutation e).symm ((B.permute e).index i a) = B.index (e i) a := by
    rw [Equiv.symm_apply_eq]
    exact (B.blockPermutation_index e i a).symm
  rw [h]
  exact blockShapeWeight_index B (e i) a

/-- **The swap of two adjacent blocks satisfies the Levi reduction condition.** For the target
shape `C = B.permute s` with `s` the transposition of the blocks `j` and `j + 1`, the weight of
`C.adjacentMerge j h` is coarser than the block weight of `C`, and among the positions of the
radical of `C` the conjugated radical of `B` cuts out exactly the radical of the merged shape. -/
theorem leviReductionWeights_adjacentSwap (j : ℕ) (h : j + 1 < B.length) :
    LeviReductionWeights (blockShapeWeight (B.permute (B.adjacentSwap j h)))
      (blockShapeWeight ((B.permute (B.adjacentSwap j h)).adjacentMerge j h))
      (blockShapeWeight B) (B.blockPermutation (B.adjacentSwap j h)) := by
  have hm := fun (i : Fin (B.permute (B.adjacentSwap j h)).length)
    (a : Fin ((B.permute (B.adjacentSwap j h)).size i)) =>
    blockShapeWeight_adjacentMerge_index (B.permute (B.adjacentSwap j h)) j h i a
  constructor
  · intro k l hkl
    obtain ⟨i, a, rfl⟩ := exists_eq_index (B.permute (B.adjacentSwap j h)) k
    obtain ⟨i', a', rfl⟩ := exists_eq_index (B.permute (B.adjacentSwap j h)) l
    rw [blockShapeWeight_index, blockShapeWeight_index] at hkl
    rw [hm i a, hm i' a']
    split_ifs <;> omega
  · intro k l hkl
    obtain ⟨i, a, rfl⟩ := exists_eq_index (B.permute (B.adjacentSwap j h)) k
    obtain ⟨i', a', rfl⟩ := exists_eq_index (B.permute (B.adjacentSwap j h)) l
    rw [blockShapeWeight_index, blockShapeWeight_index] at hkl
    rw [hm i a, hm i' a', blockShapeWeight_blockPermutation_symm B _ i a,
      blockShapeWeight_blockPermutation_symm B _ i' a', adjacentSwap_val_permute,
      adjacentSwap_val_permute]
    split_ifs <;> omega

/-- **The Levi part of an adjacent block swap.** For the target shape `C = B.permute s` of the
transposition `s` of the blocks `j` and `j + 1`, the elements of the radical of `C` that lie in the
Levi subgroup of `C.adjacentMerge j h`: the unipotent matrices that differ from the identity only
in the rows of block `j` and the columns of block `j + 1` of `C`. -/
noncomputable abbrev adjacentSwapLevi (R : CommRingCat.{u}) (j : ℕ) (h : j + 1 < B.length) :
    Langlands.GroupScheme.SubgroupFunctor (groupScheme (Fin N) R) :=
  leviUnipotent (Fin N) R (blockShapeWeight (B.permute (B.adjacentSwap j h)))
    (blockShapeWeight ((B.permute (B.adjacentSwap j h)).adjacentMerge j h))

section Integral

open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory NumberField
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.AdelicGroupPoints AdelicSubgroupPoints GeneralLinearBlockSemidirect
open scoped CategoryTheory.MonObj

variable {F : Type u} [Field F] [NumberField F]

local notation "RF" => CommRingCat.of F
local notation "GLG" => Langlands.GroupScheme.GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)

private local instance : IsAffine (GLG).X.left := isAffine_groupScheme (Fin N) (CommRingCat.of F)

private local instance : LocallyOfFiniteType (GLG).X.hom :=
  haveI : Smooth (GLG).X.hom := smoothStatement (Fin N) (CommRingCat.of F)
  inferInstance

private local instance (e m : Fin N → ℤ) :
    IsClosed (adelicPoints F GLG (leviUnipotent (Fin N) RF e m) :
      Set (AdelicGroupPoints F GLG)) :=
  isClosed_adelicPoints_leviUnipotent F e m

private local instance (e m : Fin N → ℤ) :
    LocallyCompactSpace (adelicPoints F GLG (leviUnipotent (Fin N) RF e m)) :=
  (isClosed_adelicPoints_leviUnipotent F e m).locallyCompactSpace

private local instance :
    IsAffine (blockParabolicScheme (Fin N) RF (blockShapeWeight B)).X.left :=
  AdelicBlockEisensteinGeometry.blockParabolic_isAffine F B

private local instance :
    IsClosedImmersion (blockParabolicHom (Fin N) RF (blockShapeWeight B)).hom.hom.left :=
  isClosedSubgroup_blockParabolicHom (Fin N) RF (blockShapeWeight B)

/-- **Levi reduction of an adjacent block swap.** For the standard parabolic of a block shape `B`
and the transposition `s` of its blocks `j` and `j + 1`, the elementary intertwining integral at
the permutation point of `B.blockPermutation s` equals the integral of `φ_λ(w⁻¹ x g)` over
`x ∈ (adjacentSwapLevi B F j h)(𝔸)`, for the Haar measure giving its rational quotient mass one. -/
theorem intertwiningIntegral_adjacentSwap_eq_integral_levi (j : ℕ) (h : j + 1 < B.length)
    {U V : GroupScheme (Spec (CommRingCat.of F))}
    (iU : U ⟶ blockParabolicScheme (Fin N) RF (blockShapeWeight B)) (jV : V ⟶ GLG)
    [IsAffine V.X.left] [IsClosedImmersion jV.hom.hom.left]
    (hU : SubgroupFunctor.range (iU ≫ blockParabolicHom (Fin N) RF (blockShapeWeight B)) =
      blockUnipotent (Fin N) RF (blockShapeWeight B))
    (hV : SubgroupFunctor.range jV =
      blockUnipotent (Fin N) RF (blockShapeWeight (B.permute (B.adjacentSwap j h))))
    (hUu : IsUnipotent U) {φ : AdelicGroupPoints F GLG → ℂ}
    (hφ : IsLeftInvariantUnder F GLG
      (parabolicUnipotentImage F (blockParabolicHom (Fin N) RF (blockShapeWeight B)) iU) φ)
    (hφc : Continuous φ)
    (lam : ComplexCharacterParameter F (blockParabolicScheme (Fin N) RF (blockShapeWeight B)))
    (g : AdelicGroupPoints F GLG) :
    (AdelicBlockEisensteinGeometry.isIwasawaCompact_blockParabolic F B).intertwiningIntegral iU jV
        (permPoint RF (B.blockPermutation (B.adjacentSwap j h))) φ lam g =
      ∫ x : adelicPoints F GLG (adjacentSwapLevi B RF j h),
        (AdelicBlockEisensteinGeometry.isIwasawaCompact_blockParabolic F B).parameterTwist φ lam
          ((innerAdelicPoint F GLG (permPoint RF (B.blockPermutation (B.adjacentSwap j h))))⁻¹ *
            (x : AdelicGroupPoints F GLG) * g)
        ∂normalizedHaarMeasure F GLG (adjacentSwapLevi B RF j h) :=
  intertwiningIntegral_eq_integral_levi (leviReductionWeights_adjacentSwap B j h) iU jV _
    hU hV hUu hφ hφc lam g

end Integral

end Langlands.Global.GeneralLinearIntertwiningLevi
