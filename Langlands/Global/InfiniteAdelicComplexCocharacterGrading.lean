import Langlands.Global.InfiniteAdelicCocharacterGrading
import Langlands.Algebra.HarishChandra.ParabolicIndependenceStatement
import Langlands.GroupScheme.Lie.SubgroupLieBaseChange

/-! # Cocharacter eigenspaces of the complexified archimedean Lie algebra -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.InfiniteAdelicGroupPoints

open Langlands.GroupScheme Langlands.Algebra.BaseChangeEigenvectors
open Langlands.Algebra.HarishChandra Langlands.Algebra.ComplexLieExtension

private theorem baseChange_iSup {I M : Type*} [AddCommGroup M] [Module ℝ M]
    (W : I → Submodule ℝ M) :
    (⨆ i, W i).baseChange ℂ = ⨆ i, (W i).baseChange ℂ := by
  rw [Submodule.iSup_eq_span W, Submodule.baseChange_span, Set.image_iUnion,
    Submodule.span_iUnion]
  exact iSup_congr fun i => (Submodule.baseChange_eq_span ℂ (W i)).symm

variable (F : Type u) [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {d : ℕ} (hG : SmoothOfRelativeDimension d G.X.hom)

local notation "TangentG" =>
  GroupLieAlgebra 𝓘(ℝ, smoothModel F d) (InfiniteAdelicGroupPoints F G)
local notation "ComplexTangentG" => ℂ ⊗[ℝ] TangentG

variable (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)

/-- The complexified archimedean realization of the tangent of a cocharacter at `1`. -/
def complexifiedCocharacterTangent :
    letI := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hG
    ComplexTangentG :=
  (1 : ℂ) ⊗ₜ[ℝ] cocharacterTangentVector F hG χ

/-- Each integral eigenspace of the complexified adjoint action is the scalar extension
of the real realization of the corresponding cocharacter weight space. -/
theorem eigenspace_ad_complexifiedCocharacterTangent (n : ℤ) :
    letI := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hG
    letI := smoothLieGroup F G hG
    letI : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
    (LieAlgebra.ad ℂ ComplexTangentG (complexifiedCocharacterTangent F hG χ)).eigenspace (n : ℂ) =
      (realizedTangentSubmodule F hG (weightSpace χ (Gm.powerHom _ n))).baseChange ℂ := by
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hG
  let := smoothLieGroup F G hG
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  let T := LieAlgebra.ad ℝ TangentG (cocharacterTangentVector F hG χ)
  have hT : LieAlgebra.ad ℂ ComplexTangentG (complexifiedCocharacterTangent F hG χ) =
      T.baseChange ℂ := by
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul z x =>
      simp only [complexifiedCocharacterTangent, T, LieAlgebra.ad_apply,
        LieAlgebra.ExtendScalars.bracket_tmul, one_mul, LinearMap.baseChange_tmul]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hb := baseChange_sub_smul (K := ℂ) T (n : ℝ)
  rw [map_intCast] at hb
  calc
    _ = (T.eigenspace (n : ℝ)).baseChange ℂ := by
      rw [hT, Module.End.eigenspace_def, Module.End.eigenspace_def]
      change LinearMap.ker (T.baseChange ℂ - (n : ℂ) • LinearMap.id) =
        (LinearMap.ker (T - (n : ℝ) • LinearMap.id)).baseChange ℂ
      rw [← hb, ker_baseChange]
      rfl
    _ = _ := congrArg (Submodule.baseChange ℂ)
      (eigenspace_ad_cocharacterTangentVector F hG χ n)

/-- A nonzero eigenspace of the adjoint action of the complexified cocharacter tangent
has an integer eigenvalue. -/
theorem integral_eigenvalue_ad_complexifiedCocharacterTangent (eigenvalue : ℂ) :
    letI := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hG
    letI := smoothLieGroup F G hG
    letI : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
    (LieAlgebra.ad ℂ ComplexTangentG
      (complexifiedCocharacterTangent F hG χ)).eigenspace eigenvalue ≠ ⊥ →
      ∃ n : ℤ, eigenvalue = (n : ℂ) := by
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hG
  let := smoothLieGroup F G hG
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  intro hEigenvalue
  let T := LieAlgebra.ad ℂ ComplexTangentG (complexifiedCocharacterTangent F hG χ)
  let W (n : ℤ) := realizedTangentSubmodule F hG (weightSpace χ (Gm.powerHom _ n))
  have hW : ⨆ n, W n = ⊤ := by
    simp only [W, ← realizedTangentSubmodule_iSup]
    exact (congrArg (realizedTangentSubmodule F hG) (Lie.iSup_weightSpace_powerHom_eq_top χ)).trans
      (realizedTangentSubmodule_top F hG)
  have htop : ⨆ n : ℤ, T.eigenspace (n : ℂ) = ⊤ := by
    calc
      _ = ⨆ n, (W n).baseChange ℂ :=
        iSup_congr (eigenspace_ad_complexifiedCocharacterTangent F hG χ)
      _ = ⊤ := by rw [← baseChange_iSup, hW, Submodule.baseChange_top]
  by_contra h
  let S : Set ℂ := Set.range fun n : ℤ => (n : ℂ)
  have hnot : eigenvalue ∉ S := fun ⟨n, hn⟩ => h ⟨n, hn.symm⟩
  have hsup : (⨆ c ∈ S, T.eigenspace c) = ⊤ := by
    apply top_unique
    rw [← htop]
    refine iSup_le fun n => le_iSup_of_le (n : ℂ) ?_
    exact le_iSup (fun _ : (n : ℂ) ∈ S => T.eigenspace (n : ℂ)) ⟨n, rfl⟩
  have hdisj := T.eigenspaces_iSupIndep.disjoint_biSup hnot
  rw [hsup, disjoint_top] at hdisj
  exact hEigenvalue hdisj

/-- The kernel of the complex adjoint action is the complexification of the real
realization of the weight-zero space. -/
theorem ker_ad_complexifiedCocharacterTangent :
    letI := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hG
    letI := smoothLieGroup F G hG
    letI : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
    LinearMap.ker (LieAlgebra.ad ℂ ComplexTangentG (complexifiedCocharacterTangent F hG χ)) =
      (realizedTangentSubmodule F hG (weightSpace χ (Gm.powerHom _ 0))).baseChange ℂ := by
  simpa only [Int.cast_zero, Module.End.eigenspace_zero] using
    eigenspace_ad_complexifiedCocharacterTangent F hG χ 0

/-- The sum of the positive integral eigenspaces of the complex adjoint action is the
complexification of the real realization of the positive cocharacter weight spaces. -/
theorem positiveEigenSubmodule_complexifiedCocharacterTangent :
    letI := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hG
    letI := smoothLieGroup F G hG
    letI : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
    positiveEigenSubmodule (complexifiedCocharacterTangent F hG χ) =
      (realizedTangentSubmodule F hG
        (⨆ n : ℕ, weightSpace χ (Gm.powerHom _ (n + 1)))).baseChange ℂ := by
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hG
  let := smoothLieGroup F G hG
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  let X := complexifiedCocharacterTangent F hG χ
  let T := LieAlgebra.ad ℂ ComplexTangentG X
  have hpos : positiveEigenSubmodule X = ⨆ n : ℕ, T.eigenspace ((n + 1 : ℕ) : ℂ) := by
    refine le_antisymm (iSup_le fun n => iSup_le fun hn => ?_) (iSup_le fun n => ?_)
    · cases n with
      | zero => exact (Nat.lt_irrefl 0 hn).elim
      | succ n => exact le_iSup (fun m : ℕ => T.eigenspace ((m + 1 : ℕ) : ℂ)) n
    · exact le_iSup_of_le (n + 1)
        (le_iSup (fun _ : 0 < n + 1 => T.eigenspace ((n + 1 : ℕ) : ℂ)) (Nat.zero_lt_succ n))
  rw [hpos, realizedTangentSubmodule_iSup, baseChange_iSup]
  refine iSup_congr fun n => ?_
  simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_add, Nat.cast_one] using
    eigenspace_ad_complexifiedCocharacterTangent F hG χ ((n : ℤ) + 1)

section Range

variable {H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine H.X.left] [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
  {e : ℕ} (hH : SmoothOfRelativeDimension e H.X.hom)

/-- The complexified tangent vector of a cocharacter is natural for group morphisms. -/
theorem complexifiedCocharacterTangent_naturality
    (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ H) (j : H ⟶ G) :
    letI := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F H hH
    letI := smoothChartedSpace F G hG
    letI := smoothLieGroup F H hH
    letI := smoothLieGroup F G hG
    letI : LieGroup 𝓘(ℝ, smoothModel F e) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F H) := LieGroup.of_le (n := ∞) (by simp)
    letI : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
    extendLieHom (pointTangentLieHom F hH hG j) (complexifiedCocharacterTangent F hH ψ) =
      complexifiedCocharacterTangent F hG (ψ ≫ j) := by
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F H hH
  let := smoothChartedSpace F G hG
  let := smoothLieGroup F H hH
  let := smoothLieGroup F G hG
  have hψ : Lie.targetMapLinear j F (Lie.cocharacterLieVector ψ) =
      Lie.cocharacterLieVector (ψ ≫ j) := by
    apply Additive.toMul.injective
    apply Subtype.ext
    exact Category.assoc _ _ _
  change (1 : ℂ) ⊗ₜ[ℝ] pointTangent F hH hG j (cocharacterTangentVector F hH ψ) =
    (1 : ℂ) ⊗ₜ[ℝ] cocharacterTangentVector F hG (ψ ≫ j)
  exact congrArg (fun x : TangentG => (1 : ℂ) ⊗ₜ[ℝ] x)
    ((tangentVector_naturality F hH hG j (Lie.cocharacterLieVector ψ)).trans
      (congrArg (tangentVector F G hG) hψ))

/-- The image of a complexified tangent map is the scalar extension of the real
realization of the algebraic differential's image. -/
theorem range_complexifiedPointTangent_eq_baseChange_realized (j : H ⟶ G) :
    letI := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F H hH
    letI := smoothChartedSpace F G hG
    letI := smoothLieGroup F H hH
    letI := smoothLieGroup F G hG
    letI : LieGroup 𝓘(ℝ, smoothModel F e) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F H) := LieGroup.of_le (n := ∞) (by simp)
    letI : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
    LinearMap.range (extendLieHom (pointTangentLieHom F hH hG j)).toLinearMap =
      (realizedTangentSubmodule F hG (LinearMap.range (Lie.targetMapLinear j F))).baseChange ℂ := by
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F H hH
  let := smoothChartedSpace F G hG
  let D := (pointTangent F hH hG j).toLinearMap
  change LinearMap.range (D.baseChange ℂ) = _
  rw [Lie.range_baseChange, realizedTangentSubmodule_range F hG hH j]

end Range

end Langlands.Global.InfiniteAdelicGroupPoints
