import Langlands.Ngo.Hitchin.ParameterBaseChange
import Langlands.Ngo.Hitchin.RigidifiedRepresentation

/-! # Changing the ground curve of a rigidified Picard presentation -/

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
namespace Langlands.Ngo.Hitchin

/-- Over the same parameter test, a presentation for the changed curve represents
framed torsors on the original curve at the projected mark, with its group law. -/
def RigidifiedCurveChangeStatement : Prop :=
  ∀ {B₀ B : Scheme.{u}} {X₀ A₀ : Over B₀} {X A : Over B}
    {C₀ : Over X₀.left} {C : Over X.left} {a₀ : Parameter X₀ C₀ A₀}
    {a : Parameter X C A} {p : C.left ⟶ C₀.left} {q : X.left ⟶ X₀.left}
    {s : A.left ⟶ A₀.left} {t : (family X A).left ⟶ (family X₀ A₀).left},
    ComparesParameters a₀ a p s t → p ≫ C₀.hom = C.hom ≫ q →
    ∀ (J₀ : CommGroupScheme C₀.left) [IsAffineHom J₀.X.hom]
      {Q : Scheme.{u}} (i : Q ⟶ A.left) (x : Over.mk (i ≫ A.hom) ⟶ X)
      (y : Over.mk ((i ≫ s) ≫ A₀.hom) ⟶ X₀), y.left = x.left ≫ q →
      ∀ E : RigidifiedRepresentation X ((CommGroupScheme.baseChange p).obj J₀)
        (testParameter X a (Over.mk i)) x,
        ∃ E₀ : RigidifiedRepresentation X₀ J₀ (testParameter X₀ a₀ (Over.mk (i ≫ s))) y,
          E₀.group = E.group

end Langlands.Ngo.Hitchin
