import Langlands.Stabilization.Local.Weighted.Expansions.FibreRestriction
import Langlands.Stabilization.Local.Weighted.Expansions.ChartRestriction

/-! # Restriction with the Haar normalizations on a torus quotient -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry GroupScheme
open Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm MeasureTheory
open scoped _root_.CategoryTheory.MonObj Endoscopy.SimultaneousTransfer.PointInstances

set_option maxHeartbeats 3000000 in
/-- Scheme and measure data for III.2.4. The same quotient Haar measure
occurs in the group and full stabilizer formulas. -/
structure MeasuredFibre {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (X H : SourceSpace F)
    (D : GroupScheme (Spec (CommRingCat.of F))) [IsAffine D.X.left]
    [LocallyOfFiniteType D.X.hom] where
  ordinary : H.α = Iso.refl H.G
  torus : IsTorus D
  i : X.G ⟶ H.G
  q : H.G ⟶ D
  d : rationalPoints D
  j : X.G.X ⟶ H.G.X
  closed : IsClosedSubgroup i
  exactness : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) q
  fibre : IsPullback j (Over.mkIdTerminal.from X.G.X) q.hom.hom d
  action : ∀ (U : Over (Spec (CommRingCat.of F))) (g x y : U ⟶ X.G.X),
    (g * x * (y ≫ X.α.hom.hom.hom)) ≫ j =
      (g ≫ i.hom.hom) * (x ≫ j) * (y ≫ i.hom.hom)
  generate : ∀ u : rationalPoints D, ∃ (z : rationalPoints H.G) (n : ℤ),
    z ∈ (GroupScheme.center H.G).carrier _ ∧ u = (z ≫ q.hom.hom) * d ^ n
  regular : ∀ p : Regular X.α, Nonempty (RegularModel H.α (p.val ≫ j))
  dD : Measure (rationalPoints D)
  [haar : dD.IsHaarMeasure]
  groupVolume : LevelVolume (rationalPoints.map i) (rationalPoints.map q) X.D.dg H.D.dg dD
  stabilizerVolume : ∀ p : Regular X.α,
    StabilizerVolume (rationalPoints.map i) (rationalPoints.map q)
      (X.D.full p).dh (H.D.full ⟨_, regular p⟩).dh dD

attribute [instance] MeasuredFibre.haar

set_option maxHeartbeats 4000000 in
/-- The chart and the volume formulas give a measured inclusion. When the
component indices agree, restriction induces the indicated stable maps. -/
def MeasuredFibreStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X H : SourceSpace F}
    [H.D.dg.IsMulRightInvariant] (S : StableSource X) (T : StableSource H)
    {D : GroupScheme (Spec (CommRingCat.of F))} [IsAffine D.X.left]
    [LocallyOfFiniteType D.X.hom] (C : MeasuredFibre X H D),
    ∃ A : CompactInclusion X H, A.i = rationalPoints.map C.i ∧
      (∀ x, A.j x = x ≫ C.j) ∧
      ((∀ p, X.D.index p = H.D.index (A.point p)) →
        ∃ P : TestRestriction X H, P.i = rationalPoints.map C.i ∧
          (∀ f x, P.test f x = f (x ≫ C.j)) ∧
          (∀ p, P.res.dualMap (X.tests.eval p) = H.tests.eval (A.point p)) ∧
          (∀ p, P.res.dualMap (stableRow X.tests (sourceRows X S) p) =
            stableRow H.tests (sourceRows H T) (A.point p)) ∧
          (∃ L : (H.tests.Q ⧸ stableKernel H.tests (sourceRows H T)) →ₗ[ℂ]
              (X.tests.Q ⧸ stableKernel X.tests (sourceRows X S)),
            ∀ v, L (Submodule.Quotient.mk v) = Submodule.Quotient.mk (P.res v)) ∧
          (∀ δ ∈ sourceGeom X, P.res.dualMap δ ∈ sourceGeom H) ∧
          ∀ δ ∈ stableSourceGeom X S, P.res.dualMap δ ∈ stableSourceGeom H T)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.MeasuredFibreStatement
