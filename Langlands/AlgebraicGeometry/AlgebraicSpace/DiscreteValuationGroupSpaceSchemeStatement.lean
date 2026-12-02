import Langlands.AlgebraicGeometry.AlgebraicSpace.Thickening
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! # Smooth separated group algebraic spaces of finite type over a discrete valuation ring -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.AlgebraicSpace

/-- A smooth separated group algebraic space of finite type over a discrete valuation ring
is a scheme (Bosch, Lütkebohmert and Raynaud, *Néron Models*, §6.6, Corollary 3).
Let `V` be a discrete valuation ring and `H` an fppf sheaf on schemes over `Spec V` whose
underlying presheaf carries a group structure (a presheaf of groups `G` with
`G ⋙ forget ≅ H.obj`).
Assume that `H` is an algebraic space, separated (its diagonal is a closed immersion), smooth
and of finite type over `V`: it has an étale surjective atlas by a scheme `U` whose structure
morphism to `Spec V` is smooth and quasi-compact. Then `H` is represented by a scheme `P` over
`Spec V` whose structure morphism is smooth, separated and quasi-compact. -/
def DiscreteValuationGroupSpaceSchemeStatement : Prop :=
  ∀ (V : Type u) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (H : FppfSheaf (Spec (CommRingCat.of V)))
    (G : (Over (Spec (CommRingCat.of V)))ᵒᵖ ⥤ GrpCat.{u + 1}),
    Nonempty (G ⋙ forget GrpCat.{u + 1} ≅ H.obj) →
    IsAlgebraicSpace (Spec (CommRingCat.of V)) H →
    IsClosedImmersion (Limits.diag H.obj) →
    (∃ (U : Over (Spec (CommRingCat.of V)))
      (a : (schemeYoneda _).obj U ⟶ H.obj),
      IsEtale a ∧ IsSurjective a ∧ Smooth U.hom ∧ QuasiCompact U.hom) →
    ∃ P : Over (Spec (CommRingCat.of V)),
      Smooth P.hom ∧ IsSeparated P.hom ∧ QuasiCompact P.hom ∧
        Nonempty (H.obj.RepresentableBy P)

end Langlands.AlgebraicGeometry.AlgebraicSpace
