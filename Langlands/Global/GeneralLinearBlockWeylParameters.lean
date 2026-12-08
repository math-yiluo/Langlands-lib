import Langlands.Global.GeneralLinearBlockWeylConjugation
import Langlands.Global.Factors.CuspidalPairTwistedSections
import Langlands.Global.Factors.CuspidalPairLineRegularity
import Langlands.GroupScheme.Dynamic.GeneralLinearDecomposition

/-! # The Weyl action on block determinant parameters -/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped BigOperators CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Global.AdelicBlockEisensteinGeometry

open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear AdelicGroupPoints
open Langlands.GeneralLinear (BlockShape)
open AdelicBlockScalarSections

variable (F : Type u) [Field F] {N : ℕ} (B : BlockShape N)
variable (σ : Equiv.Perm (Fin B.length))

local notation "𝕜" => CommRingCat.of F
local notation "C" => B.permute σ
local notation "P" => blockParabolicScheme (Fin N) 𝕜 (blockShapeWeight B)
local notation "Q" => blockParabolicScheme (Fin N) 𝕜 (blockShapeWeight C)
local notation "c" => Iso.hom (blockLeviIsoOfPermutation 𝕜
  (blockShapeWeight_eq_iff_of_permutedIndices B σ))
local notation "π'" => blockLimitHom (Fin N) 𝕜 (blockShapeWeight C)

/-- Inverse Levi conjugation carries the source determinant of block `σ i` to
the target determinant of block `i`. -/
theorem characterRestrict_blockLeviIsoOfPermutation_blockDeterminant (i : Fin B.length) :
    characterRestrict c (blockDeterminantCharacter 𝕜 B (σ i)) = blockDeterminantCharacter 𝕜 C i := by
  apply rationalCharacters.ext_characterEval
  intro T x
  rw [characterEval_characterRestrict]
  apply Units.ext
  rw [characterEval_blockDeterminantCharacter, characterEval_blockDeterminantCharacter]
  congr 1
  ext a b
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Category.assoc, ← Grp.comp_hom_hom,
    blockLeviIsoOfPermutation_hom_comp, Grp.comp_hom_hom, ← Category.assoc,
    GroupScheme.innerIso, GroupScheme.comp_isoOfPoints_inv, MulAut.conj_symm_apply,
    map_mul, map_mul, map_inv, pointsEquiv_constantPoint_permPoint]
  change ((permGL _ (B.blockPermutation σ).symm * _ *
      (permGL _ (B.blockPermutation σ).symm)⁻¹ : GL (Fin N) Γ(T.left, ⊤)) :
        Matrix (Fin N) (Fin N) Γ(T.left, ⊤)) (B.index (σ i) a) (B.index (σ i) b) = _
  rw [permGL_symm_conj_apply, B.blockPermutation_index, B.blockPermutation_index]

/-- The determinant of a diagonal parabolic block is the determinant of
that block of its Levi limit. -/
theorem characterRestrict_blockLimitHom_blockDeterminant (i : Fin B.length) :
    characterRestrict (blockLimitHom (Fin N) 𝕜 (blockShapeWeight B))
        (blockDeterminantCharacter 𝕜 B i) = parabolicBlockCharacter B 𝕜 i := by
  apply rationalCharacters.ext_characterEval
  intro T x
  rw [characterEval_characterRestrict, parabolicBlockCharacter, characterEval_characterRestrict]
  apply Units.ext
  rw [characterEval_blockDeterminantCharacter, characterEval_determinantCharacter,
    pointsEquiv_parabolicBlockHom, Matrix.GeneralLinearGroup.val_det_apply, pointsEquiv_blockLimitHom]
  congr 1
  ext a b
  rw [Matrix.submatrix_apply, coe_blockLeviProjection, blockDiagonalPart, Matrix.of_apply,
    B.leviProjection_apply, blockParabolicTestPointsEquiv_val,
    blockShapeWeight_index, blockShapeWeight_index]
  simp

/-- The Weyl parameter map for the canonical Levi limit of the permuted parabolic. -/
def blockPermutationWeylParameter : ComplexCharacterParameter F P →ₗ[ℂ] ComplexCharacterParameter F Q :=
  weylParameter (blockLeviInclusion F B) c π'

/-- In the block determinant coordinates the Weyl map moves each exponent with
its block. -/
theorem blockPermutationWeylParameter_determinantParameter (s : Fin B.length → ℂ) :
    blockPermutationWeylParameter F B σ (determinantParameter F B s) =
      determinantParameter F C (fun i => s (σ i)) := by
  have hχ (i : Fin B.length) :
      characterRestrict (π' ≫ c ≫ blockLeviInclusion F B)
          (parabolicBlockCharacter B 𝕜 (σ i)) = parabolicBlockCharacter C 𝕜 i := by
    rw [characterRestrict_comp, characterRestrict_comp, AddMonoidHom.comp_apply,
      AddMonoidHom.comp_apply, characterRestrict_blockLeviInclusion_parabolicBlockCharacter,
      characterRestrict_blockLeviIsoOfPermutation_blockDeterminant,
      characterRestrict_blockLimitHom_blockDeterminant]
  rw [blockPermutationWeylParameter, determinantParameter, map_sum,
    ← Equiv.sum_comp σ (fun i => weylParameter (blockLeviInclusion F B) c π'
      (s i ⊗ₜ[ℤ] parabolicBlockCharacter B 𝕜 i))]
  simp only [weylParameter_tmul, hχ, determinantParameter]
  rfl

end Langlands.Global.AdelicBlockEisensteinGeometry
