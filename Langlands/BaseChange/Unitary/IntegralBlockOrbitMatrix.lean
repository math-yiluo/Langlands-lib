import Langlands.BaseChange.Unitary.BlockAffineMatrixPoints
import Langlands.BaseChange.Unitary.IntegralBlockOrbitPoints

/-! # Matrix-entry tests for the three subgroups of a restricted block group -/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
universe u

namespace Langlands.BaseChange.Unitary

open GroupScheme AdjointPattern

private theorem mem_composite {X : Scheme.{u}} {G H L : GroupScheme X} (f : H ⟶ G) (g : L ⟶ H)
    {V : Over X} (x : V ⟶ G.X) (P : (V ⟶ G.X) → Prop)
    (h : ∀ y : V ⟶ H.X, y ∈ (SubgroupFunctor.range g).carrier V ↔ P (y ≫ f.hom.hom)) :
    x ∈ (SubgroupFunctor.range (g ≫ f)).carrier V ↔ x ∈ (SubgroupFunctor.range f).carrier V ∧ P x := by
  simp only [SubgroupFunctor.mem_range] at h ⊢
  constructor
  · rintro ⟨y,rfl⟩
    rw [Grp.comp_hom_hom, ← Category.assoc]
    exact ⟨⟨_,rfl⟩, (h _).mp ⟨y,rfl⟩⟩
  · rintro ⟨⟨y,rfl⟩, hy⟩
    obtain ⟨z,rfl⟩ := (h y).mpr hy
    exact ⟨z,(Category.assoc z g.hom.hom f.hom.hom).symm⟩

namespace IntegralBlockOrbit

variable {A : Type u} [CommRing A] {n : ℕ} (D : IntegralBlockOrbit A n)
  (k : Type u) [CommRing k] [Algebra A k]

abbrev blockCoords := (blocks D.shape D.reverse).affineMatrixPoints D.c D.involutive D.basis (D.scalarTest k)
abbrev upperCoords := (upper D.shape D.reverse).affineMatrixPoints D.c D.involutive D.basis (D.scalarTest k)

/-- Read the restricted group in tensor-valued matrix and multiplier coordinates. -/
def matrixEquiv := (D.points k).trans (D.blockCoords k)

set_option maxHeartbeats 800000 in
private theorem upper_entry (y : D.upperGroup.affinePoints (D.scalarTest k)) (w : D.W) (i j : Fin n) :
    (D.blockCoords k (y ≫ D.upperHom.hom.hom)).val.1.val.val w i j =
      (D.upperCoords k y).val.1.val.val w i j := by
  unfold blockCoords upperCoords upperHom
  rw [affineMatrixPoints_entry, affineMatrixPoints_entry, matrixPoints_inclusion]
  rfl

set_option maxHeartbeats 800000 in
private theorem upper_multiplier (y : D.upperGroup.affinePoints (D.scalarTest k)) :
    (D.blockCoords k (y ≫ D.upperHom.hom.hom)).val.2 = (D.upperCoords k y).val.2 := by
  apply Units.ext
  unfold blockCoords upperCoords upperHom
  rw [affineMatrixPoints_scalar, affineMatrixPoints_scalar, matrixPoints_inclusion]
  rfl

variable (x : Over.mk (Spec.algebraMap A k) ⟶ D.ambient.X)

set_option maxHeartbeats 800000 in
theorem triangular_entries : x ∈ (SubgroupFunctor.range D.embed).carrier _ ↔
    ∀ w i j, j < i → (D.matrixEquiv k x).val.1.val.val w i j = 0 := by
  refine (D.triangular_iff k x).trans ((affine_mem_range_inclusion D.c D.involutive D.basis
    (upper_le_blocks D.shape D.reverse) (D.points k x)).trans ?_)
  constructor
  · exact fun h w i j hij => h w i j (fun he => hij.not_ge he.2)
  · intro h w i j hij
    by_cases hle : i ≤ j
    · exact (D.matrixEquiv k x).val.1.val.property w (Set.mem_univ w) i j (fun he => hij ⟨he,hle⟩)
    · exact h w i j (lt_of_not_ge hle)

set_option maxHeartbeats 1000000 in
theorem diagonal_entries : x ∈ (SubgroupFunctor.range (D.incl ≫ D.embed)).carrier _ ↔
    ∀ w i j, i ≠ j → (D.matrixEquiv k x).val.1.val.val w i j = 0 := by
  let P := fun y : D.blockGroup.affinePoints (D.scalarTest k) =>
    ∀ w i j, i ≠ j → (D.blockCoords k y).val.1.val.val w i j = 0
  have he (y : D.upperGroup.affinePoints (D.scalarTest k)) :
      y ∈ (SubgroupFunctor.range D.diagHom).carrier _ ↔ P (y ≫ D.upperHom.hom.hom) := by
    refine (affine_mem_range_inclusion D.c D.involutive D.basis
      (diagonal_le (upper D.shape D.reverse)) y).trans ?_
    unfold P
    exact forall_congr' fun w => forall_congr' fun i => forall_congr' fun j =>
      imp_congr_right fun _ => iff_of_eq (congrArg (· = 0) (upper_entry D k y w i j).symm)
  refine (D.diagonal_iff k x).trans ((mem_composite D.upperHom D.diagHom (D.points k x) P he).trans ?_)
  exact and_iff_right_of_imp fun h => (D.triangular_iff k x).mp
    ((D.triangular_entries k x).mpr fun w i j hij => h w i j hij.ne')

set_option maxHeartbeats 1000000 in
theorem unitriangular_entries : x ∈ (SubgroupFunctor.range (kernelι D.proj ≫ D.embed)).carrier _ ↔
    (∀ w i j, j < i → (D.matrixEquiv k x).val.1.val.val w i j = 0) ∧
    (D.matrixEquiv k x).val.2 = 1 ∧ ∀ w i, (D.matrixEquiv k x).val.1.val.val w i i = 1 := by
  let P := fun y : D.blockGroup.affinePoints (D.scalarTest k) =>
    (D.blockCoords k y).val.2 = 1 ∧ ∀ w i, (D.blockCoords k y).val.1.val.val w i i = 1
  let g := unitriangularHom D.shape D.reverse D.c D.involutive D.basis
  have he (y : D.upperGroup.affinePoints (D.scalarTest k)) :
      y ∈ (SubgroupFunctor.range g).carrier _ ↔ P (y ≫ D.upperHom.hom.hom) := by
    refine (affine_mem_range_unitriangular D.c D.involutive D.basis D.shape D.reverse y).trans ?_
    unfold P
    exact and_congr (iff_of_eq (congrArg (· = 1) (upper_multiplier D k y).symm))
      (forall_congr' fun w => forall_congr' fun i =>
        iff_of_eq (congrArg (· = 1) (upper_entry D k y w i i).symm))
  refine (D.unitriangular_iff k x).trans ((mem_composite D.upperHom g (D.points k x) P he).trans ?_)
  exact and_congr ((D.triangular_iff k x).symm.trans (D.triangular_entries k x)) Iff.rfl

end IntegralBlockOrbit
end Langlands.BaseChange.Unitary
