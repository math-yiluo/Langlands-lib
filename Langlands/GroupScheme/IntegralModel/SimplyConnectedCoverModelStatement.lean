import Langlands.GroupScheme.IntegralModel.LocalField
import Langlands.GroupScheme.SimplyConnected.DerivedCover

/-! # Statement: the reductive model of the simply connected derived cover -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- **The simply connected cover of a reductive model** (Conrad 2014, Theorem 5.3.1 and
Exercise 6.5.2(i)). Let `F` be a nonarchimedean local field, `M` a reductive
model over `𝒪_F` of a group `G` over `F`, and `d : D ⟶ G`, `π : C ⟶ D` the derived subgroup of `G`
and a simply connected central cover of it. Then `C` has a reductive model over `𝒪_F` whose
integral points are the preimage of the integral points of `M` under `C(F) → G(F)`. -/
def ReductiveModelSimplyConnectedCoverStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G D C : GroupScheme (Spec (CommRingCat.of F))} (M : LocalFieldIntegralModel F G),
    IsReductive M.group → ∀ (d : D ⟶ G) (π : C ⟶ D), IsSimplyConnectedDerivedCover d π →
      ∃ N : LocalFieldIntegralModel F C, IsReductive N.group ∧
        M.integralPoints.comap (rationalPoints.map (π ≫ d)) = N.integralPoints

end Langlands.GroupScheme
