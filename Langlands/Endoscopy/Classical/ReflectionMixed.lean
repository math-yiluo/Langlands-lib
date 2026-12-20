import Langlands.Endoscopy.Classical.ReflectionInduction
import Langlands.Endoscopy.Parameter.LocalWDOperationsProof
import Langlands.Endoscopy.Parameter.WeilParity

/-! # The rectangular grade in parameter coordinates -/

noncomputable section
namespace Langlands.Endoscopy.ClassicalReflection
open Matrix Parameter Parameter.LocalKind
open scoped Kronecker

universe u
variable {m n : ℕ}

/-- Row-major indexing compatible with the lexicographic tensor of GL parameters. -/
def flatten (m n : ℕ) : Mat (Fin m) (Fin n) ≃ₗ[ℂ] (Fin (m*n) → ℂ) where
  toFun P i := P (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  invFun v := Matrix.of fun i j => v (finProdFinEquiv (i,j))
  left_inv P := by ext i j; simp
  right_inv v := by
    funext i
    exact congrArg v (finProdFinEquiv.apply_symm_apply i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem flatten_tensor (X : Sq (Fin m)) (Y : Sq (Fin n)) (P : Mat (Fin m) (Fin n)) :
    flatten m n (X * P * Yᵀ) = tensorMatrix X Y *ᵥ flatten m n P := by
  funext i
  let a := finProdFinEquiv.symm i
  change (X * P * Yᵀ) a.1 a.2 = ∑ j : Fin (m*n),
    (X a.1 (finProdFinEquiv.symm j).1 * Y a.2 (finProdFinEquiv.symm j).2) *
      P (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  rw [← Equiv.sum_comp (finProdFinEquiv (m := m) (n := n)), Fintype.sum_prod_type,
    Matrix.mul_assoc]
  simp only [Equiv.symm_apply_apply, Matrix.mul_apply, transpose_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

variable {W : Type u} [Group W] [TopologicalSpace W] {k : LocalKind}

def mixedL (X : LRep k W m) (Y : LRep k W n) := tensorL X (dualL Y)

theorem flatten_mixed (X : LRep k W m) (Y : LRep k W n) (x : LSource k W)
    (P : Mat (Fin m) (Fin n)) :
    flatten m n (mixed X.val Y.val x P) = ((mixedL X Y).val x).val *ᵥ flatten m n P := by
  have e := flatten_tensor (X.val x).val (Y.val x).invᵀ P
  rw [transpose_transpose] at e
  exact e

theorem twist_val (χ : W →ₜ* ℂˣ) (X : LRep k W m) (x : LSource k W) :
    ((twistL χ X).val x).val = (χ (weilProj k W x)).val • (X.val x).val := by
  change (GeneralLinearGroup.scalar _ (χ _) * X.val x).val = _
  rw [Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul]

theorem mixed_twist (χ ξ : W →ₜ* ℂˣ) (X : LRep k W m) (Y : LRep k W n)
    (x : LSource k W) (P : Mat (Fin m) (Fin n)) :
    mixed (twistL χ X).val (twistL ξ Y).val x P =
      ((χ (weilProj k W x)).val * ((ξ (weilProj k W x))⁻¹).val) • mixed X.val Y.val x P := by
  change ((twistL χ X).val x).val * P * (((twistL ξ Y).val x)⁻¹).val =
    _ • ((X.val x).val * P * ((Y.val x)⁻¹).val)
  rw [← map_inv, ← map_inv, twist_val, twist_val, map_inv, map_inv, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, map_inv]

variable (X : LRep nonarchimedean W m) (Y : LRep nonarchimedean W n)

theorem flatten_monodromy (P : Mat (Fin m) (Fin n)) :
    flatten m n (deligneMonodromy X * P - P * deligneMonodromy Y) =
      deligneMonodromy (mixedL X Y) *ᵥ flatten m n P := by
  unfold mixedL
  rw [deligneMonodromy_tensorL, deligneMonodromy_dualL, Matrix.add_mulVec,
    ← flatten_tensor, ← flatten_tensor, transpose_one, Matrix.mul_one, Matrix.one_mul,
    transpose_neg, transpose_transpose, Matrix.mul_neg, sub_eq_add_neg, map_add, map_neg]

theorem monodromy_twist (χ ξ : W →ₜ* ℂˣ) :
    deligneMonodromy (mixedL (twistL χ X) (twistL ξ Y)) = deligneMonodromy (mixedL X Y) := by
  simp only [mixedL, deligneMonodromy_tensorL, deligneMonodromy_dualL, deligneMonodromy_twistL]

namespace Tower
open Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)

abbrev base := weilSubgroup F (baseExtension F)
abbrev sub := (weilSubgroup F E).subgroupOf (base F)
abbrev langlands := (sub F E).comap (MonoidHom.fst (base F) SL₂)

/-- Remove the extra subgroup membership proof, leaving the Deligne coordinate intact. -/
def project : langlands F E →* LSource nonarchimedean (weilSubgroup F E) where
  toFun x := (nestedWeilEquiv F (baseExtension F) E bot_le ⟨x.val.1,x.property⟩, x.val.2)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem index_sub : (sub F E).index = Module.finrank F.Carrier E.field := by
  change (weilSubgroup F E).relIndex (weilSubgroup F (baseExtension F)) = _
  rw [baseWeil_eq_top, Subgroup.relIndex_top_right, weilSubgroup_index]

theorem index_langlands : (langlands F E).index = Module.finrank F.Carrier E.field := by
  rw [langlands, Subgroup.index_comap_of_surjective, index_sub]
  exact fun x => ⟨(x,1),rfl⟩

theorem outside (h : Module.finrank F.Carrier E.field = 2) : ∃ w : base F, w ∉ sub F E := by
  obtain ⟨w, hw, _⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.mp ((index_sub F E).trans h)
  exact ⟨w,hw⟩

end Tower
end Langlands.Endoscopy.ClassicalReflection
