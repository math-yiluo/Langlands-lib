import Langlands.Stabilization.Local.Weighted.Expansions.StableFibre
import Langlands.Stabilization.Local.Weighted.Expansions.CentralizerRestriction
import Langlands.Stabilization.Local.Weighted.SourceStability

/-! # Restriction on stable test classes and its transpose -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry GroupScheme
open Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm
open scoped _root_.CategoryTheory.MonObj Endoscopy.SimultaneousTransfer.PointInstances

set_option maxHeartbeats 3500000 in
/-- Descent from a measured compact inclusion to stable test classes
and pushforward of stable geometric distributions. -/
def FibreRestrictionStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X H : SourceSpace F}
    (S : StableSource X) (T : StableSource H) (A : CompactInclusion X H)
    {D : GroupScheme (Spec (CommRingCat.of F))}
    {R : Over (Spec (CommRingCat.of F))} (hR : IsTerminal R)
    (i : X.G ⟶ H.G) (q : H.G ⟶ D) (d : R ⟶ D.X) (j : X.G.X ⟶ H.G.X),
    H.α = Iso.refl H.G → IsTorus D →
    RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) q →
    IsPullback j (hR.from X.G.X) q.hom.hom d →
    (∀ (U : Over (Spec (CommRingCat.of F))) (g x y : U ⟶ X.G.X),
      (g * x * (y ≫ X.α.hom.hom.hom)) ≫ j =
        (g ≫ i.hom.hom) * (x ≫ j) * (y ≫ i.hom.hom)) →
    (∀ x, A.j x = x ≫ j) →
    (∀ p, X.D.index p = H.D.index (A.point p)) →
    ∃ P : TestRestriction X H, P.i = A.i ∧ P.j = A.j ∧
      (∀ p, P.res.dualMap (X.tests.eval p) = H.tests.eval (A.point p)) ∧
      (∀ p, P.res.dualMap (stableRow X.tests (sourceRows X S) p) =
        stableRow H.tests (sourceRows H T) (A.point p)) ∧
      (∃ L : (H.tests.Q ⧸ stableKernel H.tests (sourceRows H T)) →ₗ[ℂ]
          (X.tests.Q ⧸ stableKernel X.tests (sourceRows X S)),
        ∀ v, L (Submodule.Quotient.mk v) = Submodule.Quotient.mk (P.res v)) ∧
      (∀ δ ∈ sourceGeom X, P.res.dualMap δ ∈ sourceGeom H) ∧
      (∀ δ ∈ stableSourceGeom X S, P.res.dualMap δ ∈ stableSourceGeom H T)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.FibreRestrictionStatement
