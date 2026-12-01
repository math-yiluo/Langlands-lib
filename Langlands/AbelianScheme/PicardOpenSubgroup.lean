import Langlands.AbelianScheme.GroupScheme
import Langlands.AlgebraicGeometry.AlgebraicSpace.SchemeLocalGeometry
import WeilConjectures.AlgebraicGeometry.Picard.Group

/-! # Open subgroups of the relative Picard functor -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

/-- A group scheme `G` over `S` is an open subgroup of the relative Picard functor `Pic_{X/S}`
of `f : X ⟶ S` (`AlgebraicGeometry.picardFunctor f`, the fppf sheafification of
`T ↦ Pic (X ×_S T)`) through the morphism `φ` from the functor of points of `G` if `φ` is an
open immersion (`Langlands.AlgebraicGeometry.AlgebraicSpace.IsOpenImmersion`: every base change
of `φ` along a morphism from a scheme is represented by an open immersion of schemes) and `φ`
turns the group law of `G` into the group law of `Pic_{X/S}` given by the tensor product of
invertible modules (`AlgebraicGeometry.picardFunctorGrp`). This is the sense in which the
identity component `Pic⁰_{X/S}` is an open subgroup of `Pic_{X/S}` represented by a scheme
(Bosch, Lütkebohmert and Raynaud, *Néron models*, §8.4 and §9.4, Theorem 1). -/
def IsPicardOpenSubgroup {X S : Scheme.{u}} (f : X ⟶ S) (G : GroupScheme S)
    (φ : (Langlands.AlgebraicGeometry.AlgebraicSpace.schemeYoneda S).obj G.X ⟶
      (picardFunctor f).obj) : Prop :=
  Langlands.AlgebraicGeometry.AlgebraicSpace.IsOpenImmersion φ ∧
    ∀ T : Over S, ∃ h : (T ⟶ G.X) →* (picardFunctorGrp f).obj (op T),
      ∀ a : T ⟶ G.X, h a = φ.app (op T) (ULift.up a)

end Langlands.AbelianScheme
