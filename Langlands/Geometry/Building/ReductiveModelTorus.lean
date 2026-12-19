import Langlands.Geometry.Building.KPZeroSubgroups
import Langlands.GroupScheme.IntegralModel.LocalField

/-! # A torus of a reductive model with maximally split generic fibre -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Geometry.Building

open Langlands.GroupScheme

universe u

/-- Every reductive integral model `N` of a group `G` over a nonarchimedean local field `F`
contains a torus over the integers of `F` whose generic fibre is a maximally split maximal
torus of `G`: a maximally split maximal torus `t : T ⟶ G`, a reductive integral model `TN` of
`T`, and a morphism of integral models from `TN` to `N` extending `t`. Over a henselian local
ring with finite residue field a reductive group scheme is quasi-split (Conrad, *Reductive
group schemes*, Corollary 5.2.14). -/
def ReductiveModelTorusStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    (N : LocalFieldIntegralModel F G), IsReductive N.group →
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (t : T.toGrp ⟶ G)
      (TN : LocalFieldIntegralModel F T.toGrp),
      IsMaximallySplitMaximalTorus t ∧ IsReductive TN.group ∧ Nonempty (TN.Hom N t)

end Langlands.Geometry.Building
