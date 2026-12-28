import Langlands.Stabilization.Local.Weighted.Expansions.MeasuredFibre
import Langlands.Stabilization.Local.Weighted.Expansions.RegularFibre

/-! # Restriction on ordinary, stable and parabolic orbital forms -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry GroupScheme
open Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm MeasureTheory HarmonicAnalysis
open scoped _root_.CategoryTheory.MonObj Endoscopy.SimultaneousTransfer.PointInstances

set_option maxHeartbeats 5000000 in
/-- A single compact restriction with the Haar normalizations of III.2.4,
including the change of variables for the parabolic weights of III.2.7. -/
def InnerTestMapStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X H : SourceSpace F}
    [H.D.dg.IsMulRightInvariant] (S : StableSource X) (T : StableSource H)
    {D : GroupScheme (Spec (CommRingCat.of F))} [IsAffine D.X.left]
    [LocallyOfFiniteType D.X.hom] (i : X.G ⟶ H.G) (q : H.G ⟶ D)
    (d : rationalPoints D) (j : X.G.X ⟶ H.G.X),
    H.α = Iso.refl H.G → IsTorus D → IsClosedSubgroup i →
    RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) q →
    IsPullback j (Over.mkIdTerminal.from X.G.X) q.hom.hom d →
    (∀ (U : Over (Spec (CommRingCat.of F))) (g x y : U ⟶ X.G.X),
      (g * x * (y ≫ X.α.hom.hom.hom)) ≫ j =
        (g ≫ i.hom.hom) * (x ≫ j) * (y ≫ i.hom.hom)) →
    (∀ u : rationalPoints D, ∃ (z : rationalPoints H.G) (n : ℤ),
      z ∈ (GroupScheme.center H.G).carrier _ ∧ u = (z ≫ q.hom.hom) * d ^ n) →
    ∀ (dD : Measure (rationalPoints D)) [dD.IsHaarMeasure],
    LevelVolume (rationalPoints.map i) (rationalPoints.map q) X.D.dg H.D.dg dD →
    (∀ (p : Regular X.α) (h : Nonempty (RegularModel H.α (p.val ≫ j))),
      StabilizerVolume (rationalPoints.map i) (rationalPoints.map q)
        (X.D.full p).dh (H.D.full ⟨_, h⟩).dh dD) →
    ∃ (A : CompactInclusion X H) (P : TestRestriction X H),
      A.i = rationalPoints.map i ∧ (∀ x, A.j x = x ≫ j) ∧ P.i = A.i ∧ P.j = A.j ∧
      (∀ p, Nonempty (NeutralFactor A p (A.point p))) ∧
      (∀ p, P.res.dualMap (X.tests.eval p) = H.tests.eval (A.point p)) ∧
      (∀ p, P.res.dualMap (stableRow X.tests (sourceRows X S) p) =
        stableRow H.tests (sourceRows H T) (A.point p)) ∧
      (∃ L : (H.tests.Q ⧸ stableKernel H.tests (sourceRows H T)) →ₗ[ℂ]
          (X.tests.Q ⧸ stableKernel X.tests (sourceRows X S)),
        ∀ v, L (Submodule.Quotient.mk v) = Submodule.Quotient.mk (P.res v)) ∧
      (∀ δ ∈ sourceGeom X, P.res.dualMap δ ∈ sourceGeom H) ∧
      (∀ δ ∈ stableSourceGeom X S, P.res.dualMap δ ∈ stableSourceGeom H T) ∧
      ∀ {M R : SourceSpace F} (B : ParabolicSystem X M) (C : ParabolicSystem H R),
        ParabolicInclusion A B C → ∀ (p : ParabolicPoint B) (r : ParabolicPoint C),
        A.point p.ambient = r.ambient →
        (∃ E : RegularOrbitMap P p.ambient r.ambient, E.w = p.weight ∧ E.w' = r.weight) ∧
        ∀ f : SchwartzBruhat (rationalPoints H.G),
          (Integrable (orbitalIntegrand X p.ambient p.weight (P.test f)) (X.D.neutral p.ambient).ν ↔
            Integrable (orbitalIntegrand H r.ambient r.weight f) (H.D.neutral r.ambient).ν) ∧
          p.J (P.test f) = r.J f

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.InnerTestMapStatement
