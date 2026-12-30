import Langlands.Stabilization.Local.WeightedPadic.SourceChartNormalization

/-! # Compatible source measures on an intermediate twisted Levi -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy.SimultaneousTransfer

universe u

/-- Equip the middle twisted group with source data so that both charts can be
normalized for any compact subgroups giving the respective factorizations. -/
def IntermediateSourceStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X N : SourceSpace F} (P : SourceLevi X N)
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {β : G ≅ G}
    (L : LeviCoordinates X.α β) (Q : LeviCoordinates β N.α), L.Nested Q P.L →
    ∃ (D : Source β) (d : D.Converges),
      let Y : SourceSpace F := { G := G, α := β, D := D, d := d }
      CanNormalizeChart X Y L ∧ CanNormalizeChart Y N Q

#check IntermediateSourceStatement

end Langlands.Stabilization.Local.WeightedPadic
