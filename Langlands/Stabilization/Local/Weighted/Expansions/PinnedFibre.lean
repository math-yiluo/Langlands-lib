import Langlands.Stabilization.Local.Weighted.Expansions.NormFibre

/-! # Correspondence from a square of pinned tori -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open scoped _root_.CategoryTheory.MonObj Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X H : SourceSpace F} {Y Z : StableSpace F}

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

set_option maxHeartbeats 2400000 in
/-- Maps of the pinned tori compatible with the two norm maps, allowing
conjugation of the embeddings and a common change of origins. -/
structure PinnedFibre (m : LocalMatching X Y) (n : LocalMatching H Z)
    (L : MW.LeviNorm.Inclusion H.α X.α) (R : MW.LeviNorm.Inclusion Z.θ Y.θ) where
  s : m.N.chart.P.torus.toGrp ⟶ n.N.chart.P.torus.toGrp
  r : m.N.chart.Q.torus.toGrp ⟶ n.N.chart.Q.torus.toGrp
  square : CommGroupScheme.groupHom m.N.chart.ξ ≫ r = s ≫ CommGroupScheme.groupHom n.N.chart.ξ
  x : rationalPoints (geometricGroup H.G)
  y : rationalPoints (geometricGroup Z.H)
  u : rationalPoints n.N.chart.P.torus.toGrp
  source : m.N.chart.P.inclusion ≫ (bc).map L.i =
    s ≫ n.N.chart.P.inclusion ≫ ((geometricGroup H.G).innerIso x⁻¹).hom
  target : m.N.chart.Q.inclusion ≫ (bc).map R.i =
    r ≫ n.N.chart.Q.inclusion ≫ ((geometricGroup Z.H).innerIso y⁻¹).hom
  origin : L.geometric m.N.chart.e = (rationalTwist (geometricTwist H.α)).conj x
    (n.N.chart.sourceT u * n.N.chart.e)
  origin' : R.geometric m.N.chart.e' = (rationalTwist (geometricTwist Z.θ)).conj y
    (n.N.chart.targetT (n.N.chart.ξPoints u) * n.N.chart.e')

set_option maxHeartbeats 2400000 in
/-- A square of pinned tori gives the rational comparison inputs and
identifies entire geometric norm fibres, including singular ones. -/
def PinnedFibreStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X H : SourceSpace F} {Y Z : StableSpace F}
    {A : CompactInclusion X H} {B : AuxiliaryFibre Y Z}
    {m : LocalMatching X Y} {n : LocalMatching H Z}
    (L : MW.LeviNorm.Inclusion H.α X.α) (R : MW.LeviNorm.Inclusion Z.θ Y.θ)
    {D : GroupScheme (Spec (CommRingCat.of F))} (q : H.G ⟶ D),
    H.α = Iso.refl H.G → GeometricallyInner X.α → IsTorus D → IsClosedSubgroup L.i →
    RelativeRoot.IsFppfQuotient (SubgroupFunctor.range L.i) q →
    L.rational = A.j → R.rational = B.base → PinnedFibre m n L R →
    (∃ C : NormFibre A B m n, C.L = L ∧ C.R = R) ∧
    ∀ δ, (∃ t y, (rationalTwist (geometricTwist Y.θ)).conj y
      (m.N.chart.targetT t * m.N.chart.e') = δ) →
      L.geometric '' {p | m.N.chart.Related δ p} =
        {v | n.N.chart.Related (R.geometric δ) v}

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.PinnedFibreStatement
