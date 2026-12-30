import Langlands.Stabilization.Local.Weighted.Expansions.AuxiliaryFibre
import Langlands.Endoscopy.MW.LeviNorm

/-! # Geometric norm charts on an inner twisting fibre -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open scoped _root_.CategoryTheory.MonObj Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X H : SourceSpace F} {Y Z : StableSpace F}

set_option maxHeartbeats 1800000 in
/-- Two translated inclusions carrying matching pinned torus representatives
to matching representatives. Geometric conjugators on the source fibre can
be taken in the smaller group, and regularity persists over the closure. -/
structure NormFibre (A : CompactInclusion X H) (B : AuxiliaryFibre Y Z)
    (m : LocalMatching X Y) (n : LocalMatching H Z) where
  L : MW.LeviNorm.Inclusion H.α X.α
  R : MW.LeviNorm.Inclusion Z.θ Y.θ
  source : L.rational = A.j
  target : R.rational = B.base
  injective : Function.Injective L.geometric
  cover : ∀ v, ∃ g, ∀ p, (rationalTwist (geometricTwist H.α)).conj v (L.geometric p) =
    L.geometric ((rationalTwist (geometricTwist X.α)).conj g p)
  regular : ∀ p, Nonempty (RegularModel (geometricTwist X.α) p) →
    Nonempty (RegularModel (geometricTwist H.α) (L.geometric p))
  tori : ∀ t, ∃ u x y,
    (rationalTwist (geometricTwist H.α)).conj x (n.N.chart.sourceT u * n.N.chart.e) =
      L.geometric (m.N.chart.sourceT t * m.N.chart.e) ∧
    (rationalTwist (geometricTwist Z.θ)).conj y
      (n.N.chart.targetT (n.N.chart.ξPoints u) * n.N.chart.e') =
        R.geometric (m.N.chart.targetT (m.N.chart.ξPoints t) * m.N.chart.e')

set_option maxHeartbeats 1800000 in
/-- For every smaller strong row, including those with no rational match,
the rational correspondence locus in the ambient space is exactly the image. -/
def NormFibreStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X H : SourceSpace F} {Y Z : StableSpace F}
    {A : CompactInclusion X H} {B : AuxiliaryFibre Y Z}
    {m : LocalMatching X Y} {n : LocalMatching H Z}, NormFibre A B m n →
    ∀ δ : m.N.rows Y.E, B.point δ.val ∈ n.N.rows Z.E ∧
      A.j '' m.N.locus Y.E δ.val = n.N.locus Z.E (B.point δ.val)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.NormFibreStatement
