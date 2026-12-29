import Langlands.Global.ClassicalMatrixModel
import Langlands.Global.SplitBCSameLeviIntertwining
import Langlands.Global.FiniteAdelicGL.LocalFactor
import Langlands.GroupScheme.GeneralLinearSmoothProof

/-!
# Integral subgroups of the split classical groups at finite places

The isometry group schemes `FormIsometry.groupScheme J sl` are locally of finite type over the
base, since they are closed subgroup schemes of `GL_n`. For the split group `splitBC K b n` over a
number field `K` and a finite place `v`, `integralSubgroup K b n v` is the subgroup of
`G(K_v)` of elements `g` with `D g D⁻¹ ∈ GL_N(𝒪_v)`, where `D` is the diagonal matrix with
entries `2` on the first `n` coordinates in the odd orthogonal family and `1` otherwise. It is
the stabilizer of the lattice `D⁻¹ 𝒪_vᴺ`, on which the form of the matrix model is the split
Chevalley form; see `ClassicalIntegralSubgroup.md`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped Matrix CategoryTheory.MonObj

namespace Langlands.GroupScheme.FormIsometry

variable {n : Type} [Fintype n] [DecidableEq n] {R : CommRingCat.{u}}
  (J : Matrix n n R) (sl : Prop) [Decidable sl]

/-- The isometry group scheme is locally of finite type over the base: its structure morphism is
the closed immersion into `GL_n` followed by the structure morphism of `GL_n`, which is smooth. -/
instance locallyOfFiniteType_groupScheme : LocallyOfFiniteType (groupScheme J sl).X.hom := by
  have : Smooth (GeneralLinear.groupScheme n R).X.hom := GeneralLinear.smoothStatement n R
  have h : LocallyOfFiniteType ((inclusion J sl).hom.hom.left ≫
      (GeneralLinear.groupScheme n R).X.hom) := by
    have : IsClosedImmersion (inclusion J sl).hom.hom.left :=
      Corepresented.isClosedImmersion_cutHom (isCutOutBy J sl)
    infer_instance
  simpa only [Over.w] using h

end Langlands.GroupScheme.FormIsometry

namespace Langlands.Global.ClassicalMatrixModel

open _root_.Langlands.Global _root_.Langlands.GroupScheme _root_.Langlands.Endoscopy

variable (K : Type u) [Field K] (b : SplitBC.Family) (n : ℕ)

variable [NumberField K]

/-- The diagonal entries of the scaling matrix: `2` on the first `n` coordinates in the odd
orthogonal family, `1` on all other coordinates and in the symplectic family. -/
def scaleEntry (i : SplitBC.Index b n) : K :=
  if b = .oddSO ∧ i.val < n then 2 else 1

theorem scaleEntry_ne_zero (i : SplitBC.Index b n) : scaleEntry K b n i ≠ 0 := by
  unfold scaleEntry
  split_ifs
  · exact two_ne_zero
  · exact one_ne_zero

/-- The invertible diagonal scaling matrix `D = diag (scaleEntry K b n)` over `K`. -/
def scaleUnit : GL (SplitBC.Index b n) K where
  val := Matrix.diagonal (scaleEntry K b n)
  inv := Matrix.diagonal fun i => (scaleEntry K b n i)⁻¹
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (scaleEntry_ne_zero K b n i)
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (scaleEntry_ne_zero K b n i)

/-- At a finite place `v`, the homomorphism `G(K_v) → GL_N(K_v)`, `g ↦ D g D⁻¹`, where `g` is
viewed as a matrix through `FormIsometry.affinePointsEquiv` and `D` is `scaleUnit K b n` with
entries mapped into `K_v`. -/
def scaledMatrixHom (v : FinitePlace K) :
    PlaceGroupPoints K (splitBC K b n) (.inr v) →*
      GL (SplitBC.Index b n) (placeCompletion K (.inr v)) :=
  (MulAut.conj (Matrix.GeneralLinearGroup.map (algebraMap K (placeCompletion K (.inr v)))
      (scaleUnit K b n))).toMonoidHom.comp
    ((FormIsometry.subgroup (R := CommRingCat.of K) (SplitBC.gram b n K) (b = .oddSO)
        (placeCompletion K (.inr v))).subtype.comp
      (FormIsometry.affinePointsEquiv (R := CommRingCat.of K) (SplitBC.gram b n K) (b = .oddSO)
        (placeCompletion K (.inr v))).toMonoidHom)

/-- The integral subgroup of `G(K_v)` for `G = splitBC K b n`: the elements `g` with
`D g D⁻¹ ∈ GL_N(𝒪_v)`, that is, the stabilizer of the lattice `D⁻¹ 𝒪_vᴺ`. -/
def integralSubgroup (v : FinitePlace K) :
    Subgroup (PlaceGroupPoints K (splitBC K b n) (.inr v)) :=
  ((FiniteAdelicGL.localIntegral K (SplitBC.size b n) v).toSubgroup :
      Subgroup (GL (SplitBC.Index b n) (placeCompletion K (.inr v)))).comap
    (scaledMatrixHom K b n v)

theorem mem_integralSubgroup_iff (v : FinitePlace K)
    (g : PlaceGroupPoints K (splitBC K b n) (.inr v)) :
    g ∈ integralSubgroup K b n v ↔
      (∀ i j, scaledMatrixHom K b n v g i j ∈ v.adicCompletionIntegers K) ∧
        ∀ i j, (scaledMatrixHom K b n v g)⁻¹ i j ∈ v.adicCompletionIntegers K :=
  Iff.rfl

end Langlands.Global.ClassicalMatrixModel
