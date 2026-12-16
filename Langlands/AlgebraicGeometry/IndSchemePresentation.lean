import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.Topology.KrullDimension
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Sequential presentations of functors on affine tests by closed immersions. -/

universe u v

open CategoryTheory AlgebraicGeometry Opposite

namespace Langlands

/-- A presentation by an increasing sequence of schemes over `k`. The images
of the stage points exhaust the functor on every affine test. -/
structure IndSchemePresentation {k : CommRingCat.{u}} (F : CommAlgCat.{u} k ⥤ Type v) where
  X : ℕ → Over (Spec k)
  step (n : ℕ) : X n ⟶ X (n + 1)
  closed (n : ℕ) : IsClosedImmersion (step n).left
  points (n : ℕ) (A : CommAlgCat.{u} k) : ((algSpec k).obj (op A) ⟶ X n) → F.obj A
  injective (n : ℕ) (A : CommAlgCat.{u} k) : Function.Injective (points n A)
  natural (n : ℕ) {A B : CommAlgCat.{u} k} (f : A ⟶ B) (x : (algSpec k).obj (op A) ⟶ X n) :
    F.map f (points n A x) = points n B ((algSpec k).map f.op ≫ x)
  compatible (n : ℕ) (A : CommAlgCat.{u} k) (x : (algSpec k).obj (op A) ⟶ X n) :
    points (n + 1) A (x ≫ step n) = points n A x
  exhaustive (A : CommAlgCat.{u} k) (x : F.obj A) : ∃ n, x ∈ Set.range (points n A)

namespace IndSchemePresentation

variable {k : CommRingCat.{u}} {F : CommAlgCat.{u} k ⥤ Type v}

/-- Every stage is of finite type over the base. -/
def FiniteType (P : IndSchemePresentation F) : Prop :=
  ∀ n, LocallyOfFiniteType (P.X n).hom ∧ QuasiCompact (P.X n).hom

/-- Each stage embeds as a closed subscheme of finite projective space over the base. -/
def Projective (P : IndSchemePresentation F) : Prop :=
  ∀ n, IsProjectiveMorphism (P.X n).hom

/-- Supremum of the topological Krull dimensions of the stages. -/
noncomputable def dim (P : IndSchemePresentation F) : WithBot ℕ∞ :=
  ⨆ n, topologicalKrullDim (P.X n).left

end IndSchemePresentation
end Langlands
