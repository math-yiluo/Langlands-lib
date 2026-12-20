import Langlands.Stabilization.Elliptic.AdelicFibre

/-! # Rational points in a geometric fibre of adelic conjugacy classes -/

open _root_.AlgebraicGeometry Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Elliptic

/-- Geometric conjugacy is detected over the scalar extension of the adèles.
In each geometric fibre, the image of localization consists of the adelic
classes that meet the rational points. -/
def RationalImageStatement (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] : Prop :=
  Function.Injective (fromClosure F G) ∧
    ∀ (z : GeometricClass F G) (a : AdelicClasses F G z),
      a ∈ Set.range (localize F G z) ↔
        ∃ x : SectionPoints F G, ConjClasses.mk (extendSection F G (Adeles F) x) = a.val

end Langlands.Stabilization.Elliptic
