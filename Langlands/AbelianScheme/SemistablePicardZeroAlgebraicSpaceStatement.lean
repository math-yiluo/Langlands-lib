import Langlands.AbelianScheme.PicardOpenSubgroup
import Langlands.AbelianScheme.SemistableCurve
import Langlands.AlgebraicGeometry.AlgebraicSpace.SpaceBaseChange
import Mathlib.Algebra.Category.Grp.Basic

/-! # `Pic⁰` of a semistable curve over a DVR as an open subgroup algebraic space of `Pic` -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.AlgebraicSpace in
/-- **`Pic⁰` of a semistable curve over a discrete valuation ring is a smooth separated
algebraic space of finite type, open in `Pic`** (Bosch, Lütkebohmert and Raynaud,
*Néron models*, §8.3, Theorem 1; §8.4, Proposition 2 and the discussion after Theorem 3;
§9.4, Theorem 1). Let `V` be a discrete valuation ring and `x : X ⟶ Spec V` a semistable
curve. Then there are an fppf sheaf `H` on schemes over `Spec V`, a presheaf of commutative
groups `G` with an isomorphism `ι : G ⋙ forget ≅ H.obj`, and a morphism
`ψ : H.obj ⟶ Pic_{X/V}` (`AlgebraicGeometry.picardFunctor x`) such that:

- `ψ` is an open immersion of presheaves and, on `T`-points for every `V`-scheme `T`, a
  homomorphism from the group law of `G` to that of `Pic_{X/V}`
  (`AlgebraicGeometry.picardFunctorGrp x`);
- `H` is an algebraic space whose diagonal is a closed immersion (it is separated);
- `H` has an étale surjective atlas by a scheme whose structure morphism to `Spec V` is
  smooth and quasi-compact (`H` is smooth and of finite type over `V`);
- for every field `K` and every morphism `t : Spec K ⟶ Spec V`, every scheme over `Spec K`
  that represents the restriction of `H` to schemes over `Spec K` is connected.

The intended witness is the identity component `Pic⁰_{X/V}`: the subfunctor of classes whose
restriction to every fibre lies in the identity component of the Picard scheme of that
fibre. -/
def SemistablePicardZeroAlgebraicSpaceStatement : Prop :=
  ∀ (V : Type u) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (X : Scheme.{u}) (x : X ⟶ Spec (.of V)), IsSemistableCurve x →
      ∃ (H : FppfSheaf (Spec (.of V)))
        (G : (Over (Spec (.of V)))ᵒᵖ ⥤ CommGrpCat.{u + 1})
        (ι : G ⋙ forget CommGrpCat.{u + 1} ≅ H.obj)
        (ψ : H.obj ⟶ (picardFunctor x).obj),
        IsOpenImmersion ψ ∧
        (∀ T : Over (Spec (.of V)),
          ∃ h : G.obj (op T) →* (picardFunctorGrp x).obj (op T),
            ∀ g : G.obj (op T), h g = ψ.app (op T) (ι.hom.app (op T) g)) ∧
        IsAlgebraicSpace (Spec (.of V)) H ∧
        IsClosedImmersion (Limits.diag H.obj) ∧
        (∃ (U : Over (Spec (.of V))) (a : (schemeYoneda _).obj U ⟶ H.obj),
          IsEtale a ∧ IsSurjective a ∧ Smooth U.hom ∧ QuasiCompact U.hom) ∧
        ∀ (K : Type u) [Field K] (t : Spec (.of K) ⟶ Spec (.of V))
          (Q : Over (Spec (.of K))),
          Nonempty (((restrictPresheaf t).obj H.obj).RepresentableBy Q) →
            ConnectedSpace Q.left

end Langlands.AbelianScheme
