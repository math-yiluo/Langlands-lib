import Langlands.Endoscopy.Classical.ReflectionArtin

/-! # Residual refinement in the rectangular grade -/

noncomputable section
namespace Langlands.Endoscopy.ClassicalReflection
open Matrix Parameter Parameter.LocalKind Representation

universe u
variable {W : Type u} [Group W] [TopologicalSpace W] {m n : ℕ}
  {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}

/-- A basis realizing the residual parameter as a direct sum of twisted blocks.
The index set includes all opposite blocks, with their own parameters and twists. -/
structure Assembly (Y : LRep nonarchimedean W n)
    (Z : ∀ i, LRep nonarchimedean W (d i)) (χ : ι → W →ₜ* ℂˣ) where
  basis : Mat (Fin n) (Σ i, Fin (d i))
  inverse : Mat (Σ i, Fin (d i)) (Fin n)
  right : basis * inverse = 1
  left : inverse * basis = 1
  sum_action : ∀ x i, (Y.val x).val * (basis.submatrix id fun j => ⟨i,j⟩) =
      (basis.submatrix id fun j => ⟨i,j⟩) * ((twistL (χ i) (Z i)).val x).val

namespace Assembly
variable {Y : LRep nonarchimedean W n} {Z : ∀ i, LRep nonarchimedean W (d i)}
    {χ : ι → W →ₜ* ℂˣ} (a : Assembly Y Z χ)

def block (i : ι) : Mat (Fin n) (Fin (d i)) := a.basis.submatrix id fun j => ⟨i,j⟩

def columns (m : ℕ) : Mat (Fin m) (Fin n) ≃ₗ[ℂ] (∀ i, Mat (Fin m) (Fin (d i))) where
  toFun P i := (P * a.basis).submatrix id fun j => ⟨i,j⟩
  invFun Q := (Matrix.of fun r (c : Σ i, Fin (d i)) => Q c.1 r c.2) * a.inverse
  left_inv P := by
    change P * a.basis * a.inverse = P
    rw [Matrix.mul_assoc, a.right, Matrix.mul_one]
  right_inv Q := by
    simp only [Matrix.mul_assoc, a.left, Matrix.mul_one]
    rfl
  map_add' := by intro P Q; simp [Matrix.add_mul, Matrix.submatrix_add]; rfl
  map_smul' := by intro c P; simp [Matrix.submatrix_smul]; rfl

theorem columns_apply (P : Mat (Fin m) (Fin n)) (i : ι) : a.columns m P i = P * a.block i := rfl

theorem inverse_block (x : LSource nonarchimedean W) (i : ι) :
    (Y.val x).inv * a.block i = a.block i * ((twistL (χ i) (Z i)).val x).inv := by
  have h := a.sum_action x⁻¹ i
  rw [map_inv, map_inv] at h
  exact h

theorem monodromy_block (i : ι) :
    deligneMonodromy Y * a.block i = a.block i * deligneMonodromy (Z i) := by
  have h := deligneMonodromy_intertwine (twistL (χ i) (Z i)) Y (a.block i) 1 (by
    intro z
    rw [one_mul]
    exact (a.sum_action (deligneIn nonarchimedean W (deligneRoot z)) i).symm)
  rw [one_smul, deligneMonodromy_twistL] at h
  exact h.symm

variable (X : LRep nonarchimedean W m)

theorem mixed_action (x : LSource nonarchimedean W) (P : Mat (Fin m) (Fin n)) (i : ι) :
    a.columns m (mixed X.val Y.val x P) i =
      mixed X.val (twistL (χ i) (Z i)).val x (a.columns m P i) := by
  rw [columns_apply, columns_apply]
  change (X.val x).val * P * (Y.val x).inv * a.block i =
    (X.val x).val * (P * a.block i) * ((twistL (χ i) (Z i)).val x).inv
  rw [Matrix.mul_assoc, a.inverse_block]
  simp only [Matrix.mul_assoc]

theorem mixed_monodromy (P : Mat (Fin m) (Fin n)) (i : ι) :
    a.columns m (deligneMonodromy X * P - P * deligneMonodromy Y) i =
      deligneMonodromy X * a.columns m P i - a.columns m P i * deligneMonodromy (Z i) := by
  simp only [columns_apply, Matrix.sub_mul, Matrix.mul_assoc, a.monodromy_block]

theorem twisted_action (ξ : W →ₜ* ℂˣ) (x : LSource nonarchimedean W)
    (P : Mat (Fin m) (Fin n)) (i : ι) :
    a.columns m (mixed (twistL ξ X).val Y.val x P) i =
      ((ξ x.1).val * ((χ i x.1)⁻¹).val) • mixed X.val (Z i).val x (a.columns m P i) := by
  rw [mixed_action]
  exact mixed_twist ξ (χ i) X (Z i) x _

end Assembly

namespace Tower
open Langlands.LocalFactor CommonClosure
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {Y : LRep nonarchimedean (weilSubgroup F E) n}
    {Z : ∀ i, LRep nonarchimedean (weilSubgroup F E) (d i)}
    {χ : ι → weilSubgroup F E →ₜ* ℂˣ} (a : Assembly Y Z χ)
    (X : LRep nonarchimedean (weilSubgroup F E) m)

def restrictBlocks (a : Assembly Y Z χ) (f : sections X Y) (i : ι) :
    sections X (twistL (χ i) (Z i)) :=
  ⟨fun x => a.columns m (f.val x) i, by
    intro k x
    dsimp only
    rw [f.property]
    exact a.mixed_action X (project F E k) _ i⟩

def joinBlocks (a : Assembly Y Z χ) (f : ∀ i, sections X (twistL (χ i) (Z i))) : sections X Y :=
  ⟨fun x => (a.columns m).symm (fun i => (f i).val x), by
    intro k x
    apply (a.columns m).injective
    funext i
    dsimp only
    rw [LinearEquiv.apply_symm_apply]
    change (f i).val _ = a.columns m (mixed X.val Y.val (project F E k) _) i
    rw [(f i).property, a.mixed_action, LinearEquiv.apply_symm_apply]
    rfl⟩

/-- Restriction to residual columns also splits the induced mixed grade. -/
def assembled (a : Assembly Y Z χ) : sections X Y ≃ₗ[ℂ] (∀ i, sections X (twistL (χ i) (Z i))) where
  toFun := restrictBlocks X a
  invFun := joinBlocks X a
  left_inv f := by
    apply Subtype.ext
    funext x
    exact (a.columns m).symm_apply_apply (f.val x)
  right_inv g := by
    funext i
    apply Subtype.ext
    funext x
    exact congrFun ((a.columns m).apply_symm_apply (fun j => (g j).val x)) i
  map_add' f g := by
    funext i
    apply Subtype.ext
    funext x
    exact congrFun (map_add (a.columns m) (f.val x) (g.val x)) i
  map_smul' c f := by
    funext i
    apply Subtype.ext
    funext x
    exact congrFun (map_smul (a.columns m) c (f.val x)) i

theorem assembled_action (x : base F × SL₂) (f : sections X Y) (i : ι) :
    assembled X a (coind _ (rectangular X Y) x f) i =
      coind _ (rectangular X (twistL (χ i) (Z i))) x (assembled X a f i) := rfl

end Tower
end Langlands.Endoscopy.ClassicalReflection
