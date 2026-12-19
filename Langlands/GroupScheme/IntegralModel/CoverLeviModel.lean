import Langlands.GroupScheme.IntegralModel.TorusCentralizerModel
import Langlands.GroupScheme.SimplyConnected.DerivedCover
import Langlands.GroupScheme.Dynamic.Functoriality

/-! # Reductive models of preimages of Levi subgroups in the simply connected cover

Let `𝒟` be a reductive model over `𝒪 = 𝒪[F]` of a group `D` over a nonarchimedean local field
`F`, with a maximal torus `T` of `D` having a reductive model `𝒯 ⟶ 𝒟`. Let `D_sc → D_der → D`
be the simply connected cover of the derived group of `D`, and let `L ⊇ R ⊇ T` be centralizers
in `D` of split tori. The statement `CoverLeviModelStatement` asserts that the preimages
`L_sc ⊇ R_sc` of `L ⊇ R` in `D_sc` have reductive models `ℒ` and `ℛ`, with a model morphism
`ℛ ⟶ ℒ`, such that `ℒ(𝒪)` is the preimage of `𝒟(𝒪)` in `L_sc(F)` and
`ℛ(𝒪) = R_sc(F) ∩ ℒ(𝒪)`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- **Reductive models of the preimages of Levi subgroups in the simply connected cover.** Let
`𝒟` be a reductive model over `𝒪 = 𝒪[F]` of a group `D` over a nonarchimedean local field `F`,
and `t : T ⟶ D` a maximal torus with a reductive model `𝒯` and a model morphism `𝒯 ⟶ 𝒟`
extending `t`. Let `d : D_der ⟶ D` and `π : D_sc ⟶ D_der` exhibit `D_sc` as the simply
connected cover of the derived group of `D`. Let `l : L ⟶ D` be a subgroup containing `T`
(through `tL`) which is the centralizer of a split torus `a : A ⟶ L`, through `l`, and
`r : R ⟶ L` a subgroup containing `T` (through `tR`) such that `R`, through `r ≫ l`, is the
centralizer in `D` of a split torus `b : B ⟶ R`. Let `ls : L_sc ⟶ D_sc` represent the preimage
of `L` under `π ≫ d`, and `rs : R_sc ⟶ L_sc` be such that `rs ≫ ls` represents the preimage of
`R`. Then `L_sc` and `R_sc` have reductive models `ℒ` and `ℛ`, with a model morphism `ℛ ⟶ ℒ`
extending `rs`, such that `ℒ(𝒪) = {x ∈ L_sc(F) : (ls ≫ π ≫ d)(x) ∈ 𝒟(𝒪)}` and
`ℛ(𝒪) = {x ∈ R_sc(F) : rs(x) ∈ ℒ(𝒪)}`. -/
def CoverLeviModelStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {D : GroupScheme (Spec (CommRingCat.of F))} (𝒟 : LocalFieldIntegralModel F D),
    IsReductive 𝒟.group →
    ∀ {T : CommGroupScheme (Spec (CommRingCat.of F))} (t : T.toGrp ⟶ D), IsMaximalTorus t →
    ∀ 𝒯 : LocalFieldIntegralModel F T.toGrp, IsReductive 𝒯.group → Nonempty (𝒯.Hom 𝒟 t) →
    ∀ {Der Sc : GroupScheme (Spec (CommRingCat.of F))} (d : Der ⟶ D) (π : Sc ⟶ Der),
    IsSimplyConnectedDerivedCover d π →
    ∀ {L : GroupScheme (Spec (CommRingCat.of F))} (l : L ⟶ D) (tL : T.toGrp ⟶ L), tL ≫ l = t →
    ∀ {A : CommGroupScheme (Spec (CommRingCat.of F))}, IsSplitTorus A.toGrp →
    ∀ a : A.toGrp ⟶ L, (torusCentralizer (a ≫ l)).IsRepresentedBy l →
    ∀ {R : GroupScheme (Spec (CommRingCat.of F))} (r : R ⟶ L) (tR : T.toGrp ⟶ R), tR ≫ r = tL →
    ∀ {B : CommGroupScheme (Spec (CommRingCat.of F))}, IsSplitTorus B.toGrp →
    ∀ b : B.toGrp ⟶ R, (torusCentralizer (b ≫ r ≫ l)).IsRepresentedBy (r ≫ l) →
    ∀ {Ls Rs : GroupScheme (Spec (CommRingCat.of F))} (ls : Ls ⟶ Sc) (rs : Rs ⟶ Ls),
    ((SubgroupFunctor.range l).comap (π ≫ d)).IsRepresentedBy ls →
    ((SubgroupFunctor.range (r ≫ l)).comap (π ≫ d)).IsRepresentedBy (rs ≫ ls) →
    ∃ (ℒ : LocalFieldIntegralModel F Ls) (ℛ : LocalFieldIntegralModel F Rs),
      IsReductive ℒ.group ∧ IsReductive ℛ.group ∧ Nonempty (ℛ.Hom ℒ rs) ∧
      𝒟.integralPoints.comap (rationalPoints.map (ls ≫ π ≫ d)) = ℒ.integralPoints ∧
      ℒ.integralPoints.comap (rationalPoints.map rs) = ℛ.integralPoints

end Langlands.GroupScheme
