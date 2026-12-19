import Langlands.GroupScheme.IntegralModel.LocalField
import Langlands.GroupScheme.Reductive.Basic
import Langlands.GroupScheme.Rational.TorusCentralizer
import Langlands.GroupScheme.Torus.Maximal
import Langlands.GroupScheme.Torus.Split

/-! # Reductive models of centralizers of split tori over the integers of a local field

Let `𝒟` be a reductive model over `𝒪 = 𝒪[F]` of a group `D` over a nonarchimedean local field
`F`, and let `R = Z_D(A)` be the centralizer of a split torus `A ⊆ R` which contains a maximal
torus `T` of `D` having a reductive model `𝒯 ⟶ 𝒟`. The statement `TorusCentralizerModelStatement`
asserts that `R` has a reductive model `ℛ ⟶ 𝒟` with `ℛ(𝒪) = R(F) ∩ 𝒟(𝒪)`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- **Reductive models of centralizers of split tori.** Let `𝒟` be a reductive model over
`𝒪 = 𝒪[F]` of a group `D` over a nonarchimedean local field `F`, and `t : T ⟶ D` a maximal
torus with a reductive model `𝒯` and a model morphism `𝒯 ⟶ 𝒟` extending `t`. Let `r : R ⟶ D`
be a subgroup containing `T` (through `tR`) which is the centralizer of a split torus
`a : A ⟶ R`, through `r`. Then `R` has a reductive model `ℛ` with a model morphism `ℛ ⟶ 𝒟`
extending `r` and `ℛ(𝒪) = R(F) ∩ 𝒟(𝒪)`. -/
def TorusCentralizerModelStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {D R : GroupScheme (Spec (CommRingCat.of F))} (𝒟 : LocalFieldIntegralModel F D),
    IsReductive 𝒟.group →
    ∀ {T : CommGroupScheme (Spec (CommRingCat.of F))} (t : T.toGrp ⟶ D), IsMaximalTorus t →
    ∀ 𝒯 : LocalFieldIntegralModel F T.toGrp, IsReductive 𝒯.group → Nonempty (𝒯.Hom 𝒟 t) →
    ∀ (r : R ⟶ D) (tR : T.toGrp ⟶ R), tR ≫ r = t →
    ∀ {A : CommGroupScheme (Spec (CommRingCat.of F))}, IsSplitTorus A.toGrp →
    ∀ a : A.toGrp ⟶ R, (torusCentralizer (a ≫ r)).IsRepresentedBy r →
    ∃ ℛ : LocalFieldIntegralModel F R, IsReductive ℛ.group ∧ Nonempty (ℛ.Hom 𝒟 r) ∧
      𝒟.integralPoints.comap (rationalPoints.map r) = ℛ.integralPoints

end Langlands.GroupScheme
