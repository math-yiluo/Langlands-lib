import Langlands.Endoscopy.LieTrace.ParabolicDisplacement
import Langlands.Endoscopy.LieTrace.LeviHowe

/-! # Regular parabolic descent with a compact coefficient -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory QuotientIntegration SimultaneousTransfer
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u

namespace LieParabolic
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G L : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine L.X.left] [LocallyOfFiniteType L.X.hom]
  (C : LeviCoordinates (Iso.refl G) (Iso.refl L))

/-- The integrand of a regular weighted orbit, for a weight on the left quotient. -/
def term (z : Space G) (v : LeftQuotient (torus G z) → ℂ) (f : SchwartzBruhat (Space G))
    (q : LeftQuotient (torus G z)) : ℂ :=
  ActionOrbital.orbitFunction (rationalPoints G) z f.val q * v q

/-- Descent for weights with a Levi factor and the given compact factor. -/
def Descends (w : C.chart.K → ℂ) (T : SchwartzBruhat (Space G) →ₗ[ℂ] SchwartzBruhat (Space L)) :
    Prop :=
  ∀ (z : Space L), Regular L z → Regular G (incl C z) →
    ∀ {dg : Ambient G} {dl : Ambient L}, C.chart.Iwasawa dg.val dl.val →
    ∀ (m : OrbitMeasure dl.val (torus L z)) (n : OrbitMeasure dg.val (torus G (incl C z)))
      (e : torus L z ≃ₜ* torus G (incl C z)),
      (∀ t, (e t).val = C.chart.i t.val) → MeasurePreserving e m.dh n.dh →
    ∀ (v : LeftQuotient (torus G (incl C z)) → ℂ) (b : LeftQuotient (torus L z) → ℂ),
      (∀ (l : rationalPoints L) (u : C.chart.U) (k : C.chart.K),
        v (Quotient.mk _ (C.chart.i l * u.val * k.val)) = b (Quotient.mk _ l) * w k) →
    ∀ f, Integrable (term (incl C z) v f) n.ν →
      Integrable (term z b (T f)) m.ν ∧
        (lieDiscriminantFactor F (incl C z) : ℂ) * (∫ q, term (incl C z) v f q ∂n.ν) =
          (lieDiscriminantFactor F z : ℂ) * (∫ q, term z b (T f) q ∂m.ν)

end LieParabolic
open LieParabolic

/-- The displacement measure and the test integral give parabolic descent for
all compact coefficients, with one additive measure for each parabolic chart. -/
def ParabolicDescentStatement : Prop :=
  ParabolicDisplacementStatement.{u} → LieTrace.ParabolicTestStatement.{u,u} →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G L : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine L.X.left] [LocallyOfFiniteType L.X.hom]
    (C : LeviCoordinates (Iso.refl G) (Iso.refl L)),
    ∃ dN : Measure (radical C), dN.IsAddHaarMeasure ∧ Matches C dN ∧
    ∀ {H : Type u} (w : H → C.chart.K → ℂ), (∀ x, IsLocallyConstant (w x)) →
    ∃ T : H → SchwartzBruhat (Space G) →ₗ[ℂ] SchwartzBruhat (Space L),
      IsParabolicTransform T ∧ UniformTestPeriods T ∧
      (∀ x (f : SchwartzBruhat (Space G)) (y : Space L),
        let Φ := fun p : C.chart.K × radical C =>
          f.val (p.1.val⁻¹ • (incl C y + p.2.val)) * w x p.1
        Integrable Φ (C.chart.dk.prod dN) ∧ T x f y = ∫ p, Φ p ∂C.chart.dk.prod dN) ∧
      ∀ x, Descends C (w x) (T x)

end Langlands.Endoscopy.LieTrace
