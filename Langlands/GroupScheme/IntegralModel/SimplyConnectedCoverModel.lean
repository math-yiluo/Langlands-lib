import Langlands.GroupScheme.IntegralModel.LocalField
import Langlands.GroupScheme.Reductive.Basic
import Langlands.GroupScheme.Torus.Maximal
import Langlands.GroupScheme.SimplyConnected.DerivedCover

/-! # Reductive models of the simply connected cover of the derived group

Let `𝒟` be a reductive model over `𝒪 = 𝒪[F]` of a connected reductive group `D` over a
nonarchimedean local field `F`, in good position with respect to a maximal torus `T` of `D`: a
reductive model `𝒯` of `T` maps to `𝒟`. Let `π : D_sc ⟶ D_der` be the simply connected cover of
the derived subgroup `d : D_der ⟶ D`. The statement `SimplyConnectedCoverModelStatement` asserts
that `D_sc` has a reductive model `𝒟_sc` with a model morphism to `𝒟` extending `π ≫ d`, whose
integral points are the preimage of `𝒟(𝒪)` in `D_sc(F)`, and that `D_sc` has a maximal torus
lying over `T` with a reductive model mapping to `𝒟_sc`. This file states the proposition and
does not prove it.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- **Reductive models of the simply connected cover.** Let `𝒟` be a reductive model over
`𝒪 = 𝒪[F]` of a group `D` over a nonarchimedean local field `F`, and `t : T ⟶ D` a maximal
torus with a reductive model `𝒯` and a model morphism `𝒯 ⟶ 𝒟` extending `t`. Let
`d : D_der ⟶ D` and `π : D_sc ⟶ D_der` be a simply connected cover of the derived subgroup.
Then `D_sc` has a reductive model `𝒟_sc` with a model morphism `𝒟_sc ⟶ 𝒟` extending `π ≫ d` and
`𝒟_sc(𝒪) = {x ∈ D_sc(F) | (π ≫ d)(x) ∈ 𝒟(𝒪)}`, and a maximal torus `t' : T' ⟶ D_sc` mapping
into `T` (through `g`) with a reductive model `𝒯'` and a model morphism `𝒯' ⟶ 𝒟_sc` extending
`t'`. -/
def SimplyConnectedCoverModelStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {D : GroupScheme (Spec (CommRingCat.of F))} (𝒟 : LocalFieldIntegralModel F D),
    IsReductive 𝒟.group →
    ∀ {T : CommGroupScheme (Spec (CommRingCat.of F))} (t : T.toGrp ⟶ D), IsMaximalTorus t →
    ∀ 𝒯 : LocalFieldIntegralModel F T.toGrp, IsReductive 𝒯.group → Nonempty (𝒯.Hom 𝒟 t) →
    ∀ {Der Sc : GroupScheme (Spec (CommRingCat.of F))} (d : Der ⟶ D) (π : Sc ⟶ Der),
    IsSimplyConnectedDerivedCover d π →
    ∃ 𝒮 : LocalFieldIntegralModel F Sc, IsReductive 𝒮.group ∧
      Nonempty (𝒮.Hom 𝒟 (π ≫ d)) ∧
      𝒟.integralPoints.comap (rationalPoints.map (π ≫ d)) = 𝒮.integralPoints ∧
      ∃ (T' : CommGroupScheme (Spec (CommRingCat.of F))) (t' : T'.toGrp ⟶ Sc)
        (g : T'.toGrp ⟶ T.toGrp), IsMaximalTorus t' ∧ t' ≫ π ≫ d = g ≫ t ∧
        ∃ 𝒯' : LocalFieldIntegralModel F T'.toGrp, IsReductive 𝒯'.group ∧
          Nonempty (𝒯'.Hom 𝒮 t')

end Langlands.GroupScheme
