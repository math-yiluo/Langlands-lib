import Langlands.Global.GeneralLinearAdjacentSwapStagesTwist
import Langlands.Global.GeneralLinearIntertwiningDeterminantShift

/-! # Adjacent block swaps of `GL_N` as standard block-swap integrals

For a block shape `B` of `GL_N` and adjacent blocks `j`, `j + 1` of sizes `r + 1` and `t + 1`,
the intertwining integral of the adjacent swap at a point `k` of the standard compact subgroup,
with the parameter given by exponents `s_i` of the block determinants, is the standard
block-swap integral on `GL_{r+t+2}` at `1` on the line `(s_j - s_{j+1}) λ₁`, of the function
`x ↦ φ(ι(x) k)`, `ι` the embedding of the merged block. See the paired Markdown.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.GeneralLinearIntertwiningLevi

open Langlands.GeneralLinear (BlockShape)
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open AdelicGroupPoints GeneralLinearGroupPoints AdelicBlockEisensteinGeometry
open AdelicBlockScalarSections CuspidalPairEisenstein GeneralLinearResidual

variable {F : Type u} [Field F] [NumberField F]

private local instance (d : ℕ) : IsAffine (groupScheme (Fin d) (CommRingCat.of F)).X.left :=
  isAffine_groupScheme (Fin d) (CommRingCat.of F)

private local instance (d : ℕ) (R : BlockShape d) :
    IsAffine (blockParabolicScheme (Fin d) (CommRingCat.of F) (blockShapeWeight R)).X.left :=
  blockParabolic_isAffine F R

private local instance (d : ℕ) : Smooth (groupScheme (Fin d) (CommRingCat.of F)).X.hom :=
  smoothStatement (Fin d) (CommRingCat.of F)

private local instance (d : ℕ) :
    LocallyOfFiniteType (groupScheme (Fin d) (CommRingCat.of F)).X.hom :=
  inferInstance

private local instance (d : ℕ) (w : Fin d → ℤ) :
    IsClosedImmersion (blockParabolicHom (Fin d) (CommRingCat.of F) w).hom.hom.left :=
  isClosedSubgroup_blockParabolicHom (Fin d) (CommRingCat.of F) w

private local instance (d : ℕ) (w : Fin d → ℤ) :
    IsClosedImmersion (blockUnipotentHom (Fin d) (CommRingCat.of F) w).hom.hom.left :=
  isClosedSubgroup_blockUnipotentHom (Fin d) (CommRingCat.of F) w

private local instance (d : ℕ) (w : Fin d → ℤ) :
    IsAffine (blockUnipotentScheme (Fin d) (CommRingCat.of F) w).X.left :=
  let : IsAffineHom (blockUnipotentScheme (Fin d) (CommRingCat.of F) w).X.hom :=
    (isClosedSubgroup_blockUnipotentHom (Fin d) (CommRingCat.of F) w).isAffineHom
  isAffine_of_isAffineHom (blockUnipotentScheme (Fin d) (CommRingCat.of F) w).X.hom

variable (F) in
/-- The adelic points of `GL_m` are those of `GL_n` along an equality `m = n`. -/
def rankTransport {m n : ℕ} (h : m = n) :
    AdelicGroupPoints F (groupScheme (Fin m) (CommRingCat.of F)) →
      AdelicGroupPoints F (groupScheme (Fin n) (CommRingCat.of F)) :=
  fun x => h ▸ x

@[simp] theorem rankTransport_rfl {m : ℕ}
    (x : AdelicGroupPoints F (groupScheme (Fin m) (CommRingCat.of F))) :
    rankTransport F rfl x = x :=
  rfl

/-- Equal block shapes `R = R'` of `GL_d` give the same two-block swap integral, the exponents
being transported along the equality of the block counts. -/
theorem intertwiningIntegral_twoBlock_shape_congr {d a₁ b₁ a₂ b₂ : ℕ} {R R' : BlockShape d}
    (hR : R = R') (h₁ : a₁ + b₁ = d) (h₂ : a₂ + b₂ = d)
    (f : AdelicGroupPoints F (groupScheme (Fin d) (CommRingCat.of F)) → ℂ)
    (s : Fin R.length → ℂ) (g : AdelicGroupPoints F (groupScheme (Fin d) (CommRingCat.of F))) :
    (isIwasawaCompact_blockParabolic F R).intertwiningIntegral (blockUnipotentInclusion F R)
        (blockUnipotentHom (Fin d) (CommRingCat.of F) (Langlands.GeneralLinear.twoBlockWeight h₂))
        (blockSwapPoint (F := F) h₁) f (determinantParameter F R s) g =
      (isIwasawaCompact_blockParabolic F R').intertwiningIntegral (blockUnipotentInclusion F R')
        (blockUnipotentHom (Fin d) (CommRingCat.of F) (Langlands.GeneralLinear.twoBlockWeight h₂))
        (blockSwapPoint (F := F) h₁) f
        (determinantParameter F R' (fun i => s (Fin.cast (congrArg BlockShape.length hR).symm i)))
        g := by
  subst hR
  rfl

/-- The two-block swap integral on `GL_d` for the shape `blockShape r t` transported along
`r + t + 2 = d` is the standard block-swap integral on `GL_{r+t+2}` of the transported
function. -/
theorem intertwiningIntegral_rankCast_eq_blockSwapStandardIntegral {d a₁ b₁ a₂ b₂ r t : ℕ}
    (hd : r + t + 2 = d) (h₁ : a₁ + b₁ = d) (ha₁ : a₁ = r + 1) (hb₁ : b₁ = t + 1)
    (h₂ : a₂ + b₂ = d) (ha₂ : a₂ = t + 1) (hb₂ : b₂ = r + 1)
    (f : AdelicGroupPoints F (groupScheme (Fin d) (CommRingCat.of F)) → ℂ) (s₁ s₂ : ℂ) :
    (isIwasawaCompact_blockParabolic F ((blockShape r t).rankCast hd)).intertwiningIntegral
        (blockUnipotentInclusion F ((blockShape r t).rankCast hd))
        (blockUnipotentHom (Fin d) (CommRingCat.of F) (Langlands.GeneralLinear.twoBlockWeight h₂))
        (blockSwapPoint (F := F) h₁) f
        (determinantParameter F ((blockShape r t).rankCast hd) ![s₁, s₂]) 1 =
      blockSwapStandardIntegral F r t (fun x => f (rankTransport F hd x))
        (determinantParameter F (blockShape r t) ![s₁, s₂]) 1 := by
  subst ha₁ hb₁ ha₂ hb₂ hd
  rfl

section Swap

variable {N : ℕ} (B : BlockShape N) (j : ℕ) (h : j + 1 < B.length) {r t : ℕ}

/-- If the blocks `j` and `j + 1` of `B` have sizes `r + 1` and `t + 1`, the merged block of the
swapped shape has size `r + t + 2`. -/
theorem adjacentSwap_merged_size_eq (hr : B.size ⟨j, Nat.lt_of_succ_lt h⟩ = r + 1)
    (ht : B.size ⟨j + 1, h⟩ = t + 1) :
    r + t + 2 = ((B.permute (B.adjacentSwap j h)).adjacentMerge j h).size
      ((B.permute (B.adjacentSwap j h)).adjacentMergeIndex j h) := by
  rw [← adjacentSwap_source_size_add B j h, hr, ht]
  omega

/-- The source two-block shape of the adjacent swap is `blockShape r t`, transported along the
size of the merged block. -/
theorem adjacentSwapSourceShape_eq_rankCast (hr : B.size ⟨j, Nat.lt_of_succ_lt h⟩ = r + 1)
    (ht : B.size ⟨j + 1, h⟩ = t + 1) :
    adjacentSwapSourceShape B j h =
      (blockShape r t).rankCast (adjacentSwap_merged_size_eq B j h hr ht) := by
  refine BlockShape.ext_of_size rfl fun i => ?_
  fin_cases i
  · exact hr
  · exact ht

theorem permute_adjacentSwap_size_succ :
    (B.permute (B.adjacentSwap j h)).size ⟨j + 1, h⟩ = B.size ⟨j, Nat.lt_of_succ_lt h⟩ := by
  change B.size (B.adjacentSwap j h ⟨j + 1, h⟩) = _
  rw [show B.adjacentSwap j h ⟨j + 1, h⟩ = ⟨j, Nat.lt_of_succ_lt h⟩ from
    Equiv.swap_apply_right _ _]

theorem permute_adjacentSwap_size_self :
    (B.permute (B.adjacentSwap j h)).size ⟨j, Nat.lt_of_succ_lt h⟩ = B.size ⟨j + 1, h⟩ := by
  change B.size (B.adjacentSwap j h ⟨j, Nat.lt_of_succ_lt h⟩) = _
  rw [show B.adjacentSwap j h ⟨j, Nat.lt_of_succ_lt h⟩ = ⟨j + 1, h⟩ from
    Equiv.swap_apply_left _ _]

open Langlands.Automorphic.GroupSchemeFunctions GeneralLinearBlockSemidirect in
/-- **An adjacent block swap as a standard block-swap integral.** Take the hypotheses of
`intertwiningIntegral_adjacentSwap_eq_twoBlock`, and let the blocks `j`, `j + 1` of `B` have sizes
`r + 1` and `t + 1`. At a point `k` of the standard compact subgroup, the intertwining integral of
the adjacent swap at `j` with the parameter `determinantParameter F B s` is the standard
block-swap integral on `GL_{r+t+2}` at `1`, on the line `(s_j - s_{j+1}) λ₁`, of the function
`x ↦ φ(ι(x) k)`, `ι` the embedding of the merged block. -/
theorem intertwiningIntegral_adjacentSwap_eq_blockSwapStandardIntegral
    {U V : GroupScheme (Spec (CommRingCat.of F))}
    (iU : U ⟶ blockParabolicScheme (Fin N) (CommRingCat.of F) (blockShapeWeight B))
    (jV : V ⟶ groupScheme (Fin N) (CommRingCat.of F))
    [IsAffine V.X.left] [IsClosedImmersion jV.hom.hom.left]
    (hU : SubgroupFunctor.range
        (iU ≫ blockParabolicHom (Fin N) (CommRingCat.of F) (blockShapeWeight B)) =
      blockUnipotent (Fin N) (CommRingCat.of F) (blockShapeWeight B))
    (hV : SubgroupFunctor.range jV =
      blockUnipotent (Fin N) (CommRingCat.of F)
        (blockShapeWeight (B.permute (B.adjacentSwap j h))))
    (hUu : IsUnipotent U)
    {φ : AdelicGroupPoints F (groupScheme (Fin N) (CommRingCat.of F)) → ℂ}
    (hφ : IsLeftInvariantUnder F (groupScheme (Fin N) (CommRingCat.of F))
      (parabolicUnipotentImage F
        (blockParabolicHom (Fin N) (CommRingCat.of F) (blockShapeWeight B)) iU) φ)
    (hφc : Continuous φ) (s : Fin B.length → ℂ)
    (hr : B.size ⟨j, Nat.lt_of_succ_lt h⟩ = r + 1) (ht : B.size ⟨j + 1, h⟩ = t + 1)
    {k : AdelicGroupPoints F (groupScheme (Fin N) (CommRingCat.of F))}
    (hk : k ∈ standardCompactPoints F N) :
    (isIwasawaCompact_blockParabolic F B).intertwiningIntegral iU jV
        (permPoint (CommRingCat.of F) (B.blockPermutation (B.adjacentSwap j h))) φ
        (determinantParameter F B s) k =
      blockSwapStandardIntegral F r t
        (fun x => φ (adjacentMergeBlockEmbedding F (B.permute (B.adjacentSwap j h)) j h
          (rankTransport F (adjacentSwap_merged_size_eq B j h hr ht) x) * k))
        ((s ⟨j, Nat.lt_of_succ_lt h⟩ - s ⟨j + 1, h⟩) • lineParameter F r t) 1 := by
  rw [intertwiningIntegral_adjacentSwap_eq_twoBlock B j h iU jV hU hV hUu hφ hφc s hk,
    intertwiningIntegral_twoBlock_shape_congr (adjacentSwapSourceShape_eq_rankCast B j h hr ht)]
  have hs : (fun i : Fin ((blockShape r t).rankCast
      (adjacentSwap_merged_size_eq B j h hr ht)).length =>
        (![s ⟨j, Nat.lt_of_succ_lt h⟩, s ⟨j + 1, h⟩] : Fin 2 → ℂ)
          (Fin.cast (congrArg BlockShape.length
            (adjacentSwapSourceShape_eq_rankCast B j h hr ht)).symm i)) =
      ![s ⟨j, Nat.lt_of_succ_lt h⟩, s ⟨j + 1, h⟩] := by
    funext i
    fin_cases i <;> rfl
  rw [hs, intertwiningIntegral_rankCast_eq_blockSwapStandardIntegral _ _
      ((permute_adjacentSwap_size_succ B j h).trans hr)
      ((permute_adjacentSwap_size_self B j h).trans ht) _
      ((permute_adjacentSwap_size_self B j h).trans ht)
      ((permute_adjacentSwap_size_succ B j h).trans hr),
    blockSwapStandardIntegral_determinantParameter, characterLog_one]
  rw [AddMonoidHom.zero_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]

end Swap

end Langlands.Global.GeneralLinearIntertwiningLevi
