import Langlands.GroupScheme.GLFrame.Basic
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-! # Descent of frames along a faithfully flat algebra -/

noncomputable section
universe u
open CategoryTheory
open scoped MatrixGroups

namespace Langlands.GroupScheme.GLFrame

variable {R : CommRingCat.{u}} {r : ℕ} {A S T : CommAlgCat.{u} R}

/-- The structure homomorphism of a test algebra. -/
abbrev test (S : CommAlgCat.{u} R) : R ⟶ CommRingCat.of S :=
  CommRingCat.ofHom (algebraMap R S)

theorem test_comp (g : S ⟶ T) : test S ≫ CommRingCat.ofHom g.hom.toRingHom = test T := by
  ext a
  exact g.hom.commutes a

/-- Extension of a frame along a morphism of test algebras. -/
def restrictAlg {P : Projective R r} (g : S ⟶ T) (x : Frame P (test S)) :
    Frame P (test T) :=
  (test_comp g) ▸ restrict (CommRingCat.ofHom g.hom.toRingHom) x

/-- `matrix x y` is the left translation from the frame at `x` to the one at `y`.
The cocycle identity is expressed on every triple of points of the cover. -/
structure Cocycle (A : CommAlgCat.{u} R) (r : ℕ) where
  matrix : ∀ {S : CommAlgCat.{u} R}, (A ⟶ S) → (A ⟶ S) → GL (Fin r) S
  natural : ∀ {S T : CommAlgCat.{u} R} (g : S ⟶ T) (x y : A ⟶ S),
    matrix (x ≫ g) (y ≫ g) = Matrix.GeneralLinearGroup.map g.hom.toRingHom (matrix x y)
  cocycle : ∀ {S : CommAlgCat.{u} R} (x y z : A ⟶ S),
    matrix y z * matrix x y = matrix x z

/-- A compatible system of frames on the cover realizing the given transitions. -/
structure Solution (C : Cocycle A r) (P : Projective R r) where
  frame : ∀ {S : CommAlgCat.{u} R}, (A ⟶ S) → Frame P (test S)
  natural : ∀ {S T : CommAlgCat.{u} R} (g : S ⟶ T) (x : A ⟶ S),
    frame (x ≫ g) = restrictAlg g (frame x)
  transition : ∀ {S : CommAlgCat.{u} R} (x y : A ⟶ S),
    frame y = act (C.matrix x y) (frame x)

/-- Every GL cocycle over a faithfully flat algebra is effective in finite projectives. -/
def CocycleDescentStatement : Prop :=
  ∀ (R : CommRingCat.{u}) (r : ℕ) (A : CommAlgCat.{u} R),
    (test A).hom.FaithfullyFlat → ∀ C : Cocycle A r,
      ∃ P : Projective R r, Nonempty (Solution C P)

end Langlands.GroupScheme.GLFrame
