import Langlands.GroupScheme.IntegralModel.LocalField
import Langlands.GroupScheme.Reductive.Basic
import Langlands.GroupScheme.Rational.ParabolicPointConjugation

/-! # Iwasawa decomposition along a central cocharacter of a Levi subgroup

Let `𝒢` be a reductive model over `𝒪 = 𝒪[F]` of a group `G` over a nonarchimedean local field
`F`, and let `M = Z_G(ν)` be the centralizer of a cocharacter `ν` of `M`, with a reductive model
`ℳ ⟶ 𝒢` such that `ℳ(𝒪) = M(F) ∩ 𝒢(𝒪)`. The statement `LeviCocharacterIwasawaStatement`
asserts the Iwasawa decomposition `G(F) = U_G(ν)(F) M(F) 𝒢(𝒪)` and the integrality
`u m ∈ 𝒢(𝒪) ⇒ m ∈ ℳ(𝒪)` for `u ∈ U_G(ν)(F)` and `m ∈ M(F)`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- **Iwasawa decomposition along a central cocharacter of a Levi subgroup.** Let `𝒢` and `ℳ`
be reductive models over `𝒪 = 𝒪[F]` of groups `G` and `M` over a nonarchimedean local field
`F`, with a model morphism `ℳ ⟶ 𝒢` extending `m : M ⟶ G` and `ℳ(𝒪) = M(F) ∩ 𝒢(𝒪)`. Let
`ν : 𝔾_m ⟶ M` be a cocharacter whose centralizer `Z_G(ν)` in `G` is `M`, through `m`. Then every
`g ∈ G(F)` is `u m(x) k` with `u` in the dynamic unipotent subgroup `U_G(ν)(F)`, `x ∈ M(F)` and
`k ∈ 𝒢(𝒪)`; and if `u m(x) ∈ 𝒢(𝒪)` with `u ∈ U_G(ν)(F)`, then `x ∈ ℳ(𝒪)`. -/
def LeviCocharacterIwasawaStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} (𝒢 : LocalFieldIntegralModel F G)
    (ℳ : LocalFieldIntegralModel F M) (m : M ⟶ G),
    IsReductive 𝒢.group → IsReductive ℳ.group → Nonempty (ℳ.Hom 𝒢 m) →
    𝒢.integralPoints.comap (rationalPoints.map m) = ℳ.integralPoints →
    ∀ ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ M,
      (Dynamic.centralizer (ν ≫ m)).IsRepresentedBy m →
      (∀ g : rationalPoints G, ∃ x : rationalPoints M,
        ∃ u ∈ (Dynamic.unipotent (ν ≫ m)).rationalPoints, ∃ k ∈ 𝒢.integralPoints,
          g = u * rationalPoints.map m x * k) ∧
      ∀ u ∈ (Dynamic.unipotent (ν ≫ m)).rationalPoints, ∀ x : rationalPoints M,
        u * rationalPoints.map m x ∈ 𝒢.integralPoints → x ∈ ℳ.integralPoints

end Langlands.GroupScheme
