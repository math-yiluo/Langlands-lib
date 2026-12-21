import Langlands.GroupScheme.IntegralModel.LocalField
import Langlands.GroupScheme.IntegralModel.UnramifiedSplitMaximalTorus
import Langlands.GroupScheme.Reductive.Basic
import Langlands.GroupScheme.Adjoint.InnerAction
import Mathlib.NumberTheory.LocalField.Basic

/-!
# Adjoint conjugates of hyperspecial subgroups in good position

Let `F` be a nonarchimedean local field, `G` a connected reductive group over `F` with adjoint
quotient `p : G → G_ad`, and `A ⊂ G` a split subtorus (in applications the split component
`A_{M₀}` of a Levi subgroup `M₀`). A hyperspecial subgroup `K = M(𝒪[F])` of `G(F)` is *in good
position relative to `A`* when its model `M` carries a split `𝒪[F]`-torus whose special and
generic fibres are maximal split tori and whose generic fibre contains `A`; equivalently, the
hyperspecial vertex of `K` lies in the apartment of a maximal split torus of `G` that contains
`A`. The proposition `HyperspecialAdjointPositionStatement` says: if two hyperspecial subgroups
in good position relative to `A` are conjugate under an element of `G_ad(F)`, then they are
conjugate under an element of `G_ad(F)` acting trivially on `A`.

This is the adjoint-group form of the argument in C. Mœglin and J.-L. Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VI.2.2, proof of (5) (printed
pp. 624–625). The file states the proposition and does not prove it.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.BruhatTits.SpecialCompact

/-- A model `M` of `G` over `𝒪[F]` is a *hyperspecial model in good position relative to*
`i : A → G` when its special fibre is connected reductive (so that `M.integralPoints` is a
hyperspecial subgroup of `G(F)`) and there are a split `𝒪[F]`-torus `S` and a closed embedding
`j : S → M` whose special fibre and generic fibre `M.genericTorusMap S j` are maximal split tori,
with `i` factoring through the generic fibre. -/
def IsHyperspecialModelInGoodPosition {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} (M : LocalFieldIntegralModel F G)
    {A : CommGroupScheme (Spec (CommRingCat.of F))} (i : A.toGrp ⟶ G) : Prop :=
  IsConnectedReductive
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group) ∧
    ∃ (S : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F]))) (j : S.toGrp ⟶ M.group),
      IsSplitTorus S.toGrp ∧ IsClosedSubgroup j ∧
        IsMaximalSplitTorus
          (T := (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj S)
          ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).map j) ∧
        IsMaximalSplitTorus (M.genericTorusMap S j) ∧
        ∃ f : A.toGrp ⟶ ((CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj S).toGrp,
          f ≫ M.genericTorusMap S j = i

/-- **Adjoint conjugacy of hyperspecial subgroups in good position** (Mœglin–Waldspurger,
vol. 2, VI.2.2, proof of (5), printed pp. 624–625, transposed from `G(F)` to `G_ad(F)`). Let
`F` be a nonarchimedean local field, `p : G → G_ad` an adjoint quotient of a connected reductive
group `G` over `F`, acting on `G` by the inner action `hp.innerAction`, and `i : A → G` a split
subtorus. Let `M` and `M'` be hyperspecial models of `G` in good position relative to `i`. If
some `x ∈ G_ad(F)` carries `K = M.integralPoints` onto `K' = M'.integralPoints`, then some
`m ∈ G_ad(F)` acting as the identity on `A` (on the points of `A` over every scheme over `F`)
also carries `K` onto `K'`. -/
def HyperspecialAdjointPositionStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G Gad : GroupScheme (Spec (CommRingCat.of F))) (p : G ⟶ Gad) (hp : IsAdjointQuotient p)
    (A : CommGroupScheme (Spec (CommRingCat.of F))) (i : A.toGrp ⟶ G), IsSplitSubtorus i →
    ∀ (M M' : LocalFieldIntegralModel F G),
      IsHyperspecialModelInGoodPosition M i → IsHyperspecialModelInGoodPosition M' i →
    ∀ x : rationalPoints Gad,
      hp.innerAction.act x '' (M.integralPoints : Set (rationalPoints G)) =
          (M'.integralPoints : Set (rationalPoints G)) →
        ∃ m : rationalPoints Gad,
          (∀ (T : Over (Spec (CommRingCat.of F))) (z : T ⟶ A.toGrp.X),
            hp.innerAction.act
                ((Over.homMk T.hom : T ⟶ Over.mk (𝟙 (Spec (CommRingCat.of F)))) ≫ m)
                (z ≫ i.hom.hom) = z ≫ i.hom.hom) ∧
          hp.innerAction.act m '' (M.integralPoints : Set (rationalPoints G)) =
            (M'.integralPoints : Set (rationalPoints G))

end Langlands.BruhatTits.SpecialCompact
