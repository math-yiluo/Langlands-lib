import Langlands.Stabilization.Local.Weighted.Expansions.StableFibre

/-! # Discriminants in an inner fibre chart -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Endoscopy.SimultaneousTransfer
open scoped _root_.CategoryTheory.MonObj

universe u

set_option maxHeartbeats 2400000 in
/-- The actual differential of the inclusion intertwines the adjoint
operators, with fixed representatives for the cokernel. In particular
the two moving determinants and normalized discriminant factors agree. -/
def FibreDiscriminantStatement : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k] {G H D : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    (θ : G ≅ G) (i : G ⟶ H) (q : H ⟶ D) (j : G.X ⟶ H.X),
    IsConnectedReductive H → IsTorus D → IsClosedSubgroup i →
    RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) q →
    (∀ (T : Over (Spec (CommRingCat.of k))) (g x y : T ⟶ G.X),
      (g * x * (y ≫ θ.hom.hom.hom)) ≫ j =
        (g ≫ i.hom.hom) * (x ≫ j) * (y ≫ i.hom.hom)) →
    ∀ x : rationalPoints G,
    let l := GroupScheme.Lie.targetMapLinear i k
    let a := adjointDifferential θ x
    let b := adjointDifferential (Iso.refl H) (x ≫ j)
    Function.Injective l ∧ (∀ v, b (l v) = l (a v)) ∧
    (∀ w, ∃ v, b (w - l v) = w - l v) ∧ movingDet a = movingDet b ∧
    ∀ [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k],
      sqrtDiscriminant θ x = sqrtDiscriminant (Iso.refl H) (x ≫ j)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.FibreDiscriminantStatement
