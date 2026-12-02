import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.TorsionFinitePushforwardReduction

/-!
# Compactly supported cohomology of a finite direct image

This file proves `TorsionCompactCohomologyFiniteLowerStarStatement`: for quasi-compact morphisms
`a : S ⟶ Spec k`, `b : T ⟶ Spec k` admitting compactifications, a finite morphism `g : T ⟶ S`
with `g ≫ a = b`, a finite field `Λ` and an étale sheaf `G` of `Λ`-modules on `T`,
`H^i_c(S_k̄, g_* G) ≅ H^i_c(T_k̄, G)` for every `i` (`torsionCompactCohomology` of
`Langlands.Correspondence.Laumon.EulerPoincare`). This is the degeneration of the Leray spectral
sequence for a finite morphism used in Raynaud's proof of Lemme 1 (Raynaud 1965, §4).

The isomorphism is assembled from the following isomorphisms of the étale six-functor formalism,
where `g_k̄ : T_k̄ ⟶ S_k̄` is the base change of `g` (`Scheme.Hom.geometricFiberMap`) and
`a_k̄`, `b_k̄` are the structure morphisms of the geometric fibres over `Spec k̄`:

* finite base change `p_S^* g_* G ≅ g_k̄* p_T^* G`
  (`AlgebraicGeometry.Etale.isIso_baseChangeMap_of_isFinite`);
* `g_k̄*` is exact, so on a sheaf in degree `0` its derived functor is `g_k̄*` itself
  (`Functor.mapDerivedCategorySingleFunctor`,
  `AlgebraicGeometry.Etale.rightDerivedFunctorLowerStarIsoMapDerivedCategory`);
* `g_k̄` is finite, hence proper, so `Rg_k̄! ≅ Rg_k̄*`
  (`AlgebraicGeometry.Etale.rightDerivedLowerShriekIsoRightDerivedLowerStar`);
* `R(b_k̄)_! ≅ R(a_k̄)_! ∘ R(g_k̄)_!` since `g_k̄ ≫ a_k̄ = b_k̄`
  (`AlgebraicGeometry.Etale.rightDerivedLowerShriekCompIsoOfEq`).

## Main results

* `torsionCompactCohomologyFiniteLowerStar`: the proof of
  `TorsionCompactCohomologyFiniteLowerStarStatement`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.Henniart.Laumon

open Etale

-- The six-functor constructions on étale sheaves of `ModuleCat Λ` use the derived categories
-- `HasDerivedCategory.ofIsGrothendieckAbelian`; this instance would otherwise be found first.
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

set_option synthInstance.maxHeartbeats 400000 in
/-- **Compactly supported cohomology is unchanged by a finite direct image.** For a finite
morphism `g : T ⟶ S` of `k`-schemes with compactifiable quasi-compact structure morphisms, a
finite field `Λ` and an étale sheaf `G` of `Λ`-modules on `T`,
`H^i_c(S_k̄, g_* G) ≅ H^i_c(T_k̄, G)`: finite base change to `k̄`, exactness of the finite direct
image, `Rg_! = Rg_*` for the proper morphism `g_k̄`, and the composition isomorphism
`R(b_k̄)_! ≅ R(a_k̄)_! ∘ R(g_k̄)_!`. -/
theorem torsionCompactCohomologyFiniteLowerStar :
    TorsionCompactCohomologyFiniteLowerStarStatement.{u} := by
  intro k _ S T a b _ _ _ _ g _ hw Λ _ _ _ G i
  -- the base change square of `g` to `k̄`, and finite base change `p_S^* g_* ≅ g_k̄* p_T^*`
  have sq := (Scheme.Hom.isPullback_geometricFiberMap g hw).flip
  have := Etale.isIso_baseChangeMap_of_isFinite (ModuleCat.{u + 1} Λ) sq
  let e₁ := asIso ((Etale.baseChangeMap (ModuleCat.{u + 1} Λ) sq.toCommSq).app G)
  let gk := Scheme.Hom.geometricFiberMap g hw
  have : IsFinite gk :=
    Scheme.Hom.geometricFiberMap_of_isStableUnderBaseChange (P := @IsFinite) g hw ‹_›
  have w : gk ≫ a.geometricFiberToAlgebraicClosure = b.geometricFiberToAlgebraicClosure :=
    Scheme.Hom.geometricFiberMap_comp_geometricFiberToAlgebraicClosure g hw
  let H := (Etale.upperStar (ModuleCat.{u + 1} Λ) b.geometricFiberProj).obj G
  let M := (DerivedCategory.singleFunctor (Sheaf (Scheme.smallEtaleTopology _)
    (ModuleCat.{u + 1} Λ)) 0).obj H
  -- `g_k̄* H[0] ≅ R(g_k̄)_* H[0] ≅ R(g_k̄)_! H[0]`
  let e₂ : (DerivedCategory.singleFunctor _ 0).obj ((gk)_*[ModuleCat.{u + 1} Λ].obj H) ≅
      (R(gk)_![ModuleCat.{u + 1} Λ]).obj M :=
    (((gk)_*[ModuleCat.{u + 1} Λ]).mapDerivedCategorySingleFunctor 0).symm.app H ≪≫
      (Etale.rightDerivedFunctorLowerStarIsoMapDerivedCategory _ gk).symm.app M ≪≫
      (Etale.rightDerivedLowerShriekIsoRightDerivedLowerStar _ gk).symm.app M
  -- `R(a_k̄)_! R(g_k̄)_! ≅ R(b_k̄)_!`
  let e₃ := (Etale.rightDerivedLowerShriekCompIsoOfEq Λ gk a.geometricFiberToAlgebraicClosure
    b.geometricFiberToAlgebraicClosure w).symm.app M
  let E := (R(a.geometricFiberToAlgebraicClosure)_![ModuleCat.{u + 1} Λ]).mapIso
        ((DerivedCategory.singleFunctor _ 0).mapIso e₁ ≪≫ e₂) ≪≫ e₃
  exact ⟨(Etale.cohomology (ModuleCat.{u + 1} Λ) _ i).mapIso E⟩

end Langlands.Henniart.Laumon
