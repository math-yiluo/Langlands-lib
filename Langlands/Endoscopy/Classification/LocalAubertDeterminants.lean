import Langlands.Endoscopy.Classification.LocalAubertRank
import Langlands.GroupScheme.Rational.BlockCharacterProof
import Langlands.GroupScheme.Products

/-! # Block determinant coordinates for the change of support rank -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
namespace Langlands.Endoscopy.Classification.LeviRestriction
open GroupScheme
universe a
variable {k : Type a} [Field k]
    {L M N : GroupScheme (Spec (CommRingCat.of k))} (e : M ≅ L ⊗ N)

def leftIn : L ⟶ M := lift (𝟙 L) 0 ≫ e.inv
def rightIn : N ⟶ M := lift 0 (𝟙 N) ≫ e.inv
def leftOut : M ⟶ L := e.hom ≫ fst L N
def rightOut : M ⟶ N := e.hom ≫ snd L N

@[simp] theorem left_left : leftIn e ≫ leftOut e = 𝟙 L := by
  simp [leftIn, leftOut]

@[simp] theorem right_right : rightIn e ≫ rightOut e = 𝟙 N := by
  simp [rightIn, rightOut]

@[simp] theorem left_right : leftIn e ≫ rightOut e = 0 := by
  simp [leftIn, rightOut]

@[simp] theorem right_left : rightIn e ≫ leftOut e = 0 := by
  simp [rightIn, leftOut]

private theorem trivial_point {T : Over (Spec (CommRingCat.of k))} (x : T ⟶ M.X) :
    x ≫ (0 : M ⟶ N).hom.hom = 1 := MonObj.comp_one x

theorem point_decomposition {T : Over (Spec (CommRingCat.of k))} (x : T ⟶ M.X) :
    (x ≫ (leftOut e ≫ leftIn e).hom.hom) * (x ≫ (rightOut e ≫ rightIn e).hom.hom) = x := by
  apply (cancel_mono e.hom.hom.hom).mp
  apply (productPointsEquiv L N T).injective
  apply Prod.ext
  · change _ ≫ e.hom.hom.hom ≫ (fst L N).hom.hom = _ ≫ e.hom.hom.hom ≫ (fst L N).hom.hom
    rw [← Grp.comp_hom_hom, ← leftOut, MonObj.mul_comp]
    simp only [Category.assoc, ← Grp.comp_hom_hom, left_left, right_left, Category.comp_id,
      Limits.comp_zero, trivial_point, mul_one]
  · change _ ≫ e.hom.hom.hom ≫ (snd L N).hom.hom = _ ≫ e.hom.hom.hom ≫ (snd L N).hom.hom
    rw [← Grp.comp_hom_hom, ← rightOut, MonObj.mul_comp]
    simp only [Category.assoc, ← Grp.comp_hom_hom, left_right, right_right, Category.comp_id,
      Limits.comp_zero, trivial_point, one_mul]

theorem character_decomposition (χ : rationalCharacters M) :
    characterRestrict (leftOut e) (characterRestrict (leftIn e) χ) +
      characterRestrict (rightOut e) (characterRestrict (rightIn e) χ) = χ := by
  apply rationalCharacters.ext_characterEval
  intro T x
  rw [← AddMonoidHom.comp_apply, ← characterRestrict_comp, ← AddMonoidHom.comp_apply,
    ← characterRestrict_comp, characterEval_add, characterEval_characterRestrict,
    characterEval_characterRestrict, ← map_mul, point_decomposition]

theorem rat_decomposition (χ : ℚ ⊗[ℤ] rationalCharacters M) :
    rationalCharacterRestrictRat (leftOut e) (rationalCharacterRestrictRat (leftIn e) χ) +
    rationalCharacterRestrictRat (rightOut e) (rationalCharacterRestrictRat (rightIn e) χ) = χ := by
  refine TensorProduct.inductionOn χ ?_ ?_
  · intro q ψ
    simp only [rationalCharacterRestrictRat_tmul, ← TensorProduct.tmul_add,
      character_decomposition]
  · intro a b ha hb
    rw [map_add, map_add, map_add, map_add, add_add_add_comm, ha, hb]

theorem leftInv (χ : ℚ ⊗[ℤ] rationalCharacters L) :
    rationalCharacterRestrictRat (leftIn e) (rationalCharacterRestrictRat (leftOut e) χ) = χ := by
  refine TensorProduct.inductionOn χ ?_ ?_
  · intro q ψ
    rw [rationalCharacterRestrictRat_tmul, rationalCharacterRestrictRat_tmul,
      ← AddMonoidHom.comp_apply, ← characterRestrict_comp, left_left, characterRestrict_id]
    rfl
  · intro a b ha hb
    rw [map_add, map_add, ha, hb]

theorem rightZero (χ : ℚ ⊗[ℤ] rationalCharacters L) :
    rationalCharacterRestrictRat (rightIn e) (rationalCharacterRestrictRat (leftOut e) χ) = 0 := by
  refine TensorProduct.inductionOn χ ?_ ?_
  · intro q ψ
    have h : characterRestrict (0 : N ⟶ L) ψ = 0 := by
      apply rationalCharacters.ext_characterEval
      intro T x
      rw [characterEval_characterRestrict, trivial_point, map_one, characterEval_zero]
    rw [rationalCharacterRestrictRat_tmul, rationalCharacterRestrictRat_tmul,
      ← AddMonoidHom.comp_apply, ← characterRestrict_comp, right_left, h, TensorProduct.tmul_zero]
  · intro a b ha hb
    rw [map_add, map_add, ha, hb, zero_add]

/-- Pullback along the first projection realizes the kernel of restriction to the
second factor. Restricting to the first factor is its inverse. -/
def kernelEquiv : (ℚ ⊗[ℤ] rationalCharacters L) ≃ₗ[ℚ]
    LinearMap.ker (rationalCharacterRestrictRat (rightIn e)) where
  toFun χ := ⟨rationalCharacterRestrictRat (leftOut e) χ, rightZero e χ⟩
  invFun χ := rationalCharacterRestrictRat (leftIn e) χ.val
  left_inv := leftInv e
  right_inv χ := by
    apply Subtype.ext
    have h := rat_decomposition e χ.val
    rw [LinearMap.mem_ker.mp χ.property, map_zero, add_zero] at h
    exact h
  map_add' a b := Subtype.ext (map_add (rationalCharacterRestrictRat (leftOut e)) a b)
  map_smul' q a := Subtype.ext (map_smul (rationalCharacterRestrictRat (leftOut e)) q a)

open GroupScheme.GeneralLinear
variable {m : ℕ} (B : Langlands.GeneralLinear.BlockShape m)
    (f : M ≅ blockLeviScheme (Fin m) (CommRingCat.of k) (blockShapeWeight B) ⊗ N)

/-- A product with the general linear block Levi removes one determinant
coordinate per block, independently of the sizes. -/
def ofBlocks : LeviRestriction M N B.length where
  inclusion := rightIn f
  projection := rightOut f
  retract := right_right f
  basis := ((blockDeterminantBasis B (CommRingCat.of k)).baseChange ℚ).map (kernelEquiv f)

theorem ofBlocks_basis (i : Fin B.length) :
    ((ofBlocks B f).basis i).val =
      1 ⊗ₜ[ℤ] characterRestrict (leftOut f) (blockDeterminantCharacter (CommRingCat.of k) B i) := by
  have h := Module.Basis.map_apply
    ((blockDeterminantBasis B (CommRingCat.of k)).baseChange ℚ) (kernelEquiv f) i
  rw [Module.Basis.baseChange_apply, blockDeterminantBasis_apply] at h
  exact congrArg Subtype.val h

end Langlands.Endoscopy.Classification.LeviRestriction
