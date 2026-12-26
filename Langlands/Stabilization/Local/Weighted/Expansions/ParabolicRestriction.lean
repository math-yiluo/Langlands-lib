import Langlands.Stabilization.Local.Weighted.Expansions.CentralizerRestriction
import Langlands.TraceFormula.Local.Equisingular

/-! # Restriction for Arthur weights from parabolic heights -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted.Expansions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open QuotientIntegration HarmonicAnalysis TraceFormula.Local
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M H R : SourceSpace F}

/-- The parabolic heights for one pair and the measure of its relative space. -/
structure ParabolicSystem (X M : SourceSpace F) where
  I : Type
  [finite : Finite I]
  V : Type
  [group : NormedAddCommGroup V]
  [space : NormedSpace ℝ V]
  [dim : FiniteDimensional ℝ V]
  [meas : MeasurableSpace V]
  [borel : BorelSpace V]
  P : ParabolicHeights X.α M.α I V
  dV : Measure V
  [haar : dV.IsAddHaarMeasure]

attribute [instance] ParabolicSystem.finite ParabolicSystem.group ParabolicSystem.space
  ParabolicSystem.dim ParabolicSystem.meas ParabolicSystem.borel ParabolicSystem.haar

/-- A regular point in the Levi chart whose neutral centralizer factors through the Levi. -/
structure ParabolicPoint (B : ParabolicSystem X M) where
  m : rationalPoints M.G
  regular : Nonempty (RegularModel X.α (B.P.point m))
  equi : B.P.Equisingular (X.D.model ⟨_, regular⟩).toSemisimpleModel

namespace ParabolicPoint

variable {B : ParabolicSystem X M} (p : ParabolicPoint B)

def ambient : Regular X.α := ⟨B.P.point p.m, p.regular⟩

def weight : OrbitDomain X p.ambient → ℝ :=
  B.P.orbitWeight B.dV (X.D.model p.ambient).toSemisimpleModel p.equi

def J (f : SchwartzBruhat (rationalPoints X.G)) : ℂ :=
  B.P.semisimpleJ B.dV (X.D.model p.ambient).toSemisimpleModel p.equi
    (X.D.neutral p.ambient) X.D.ω f

end ParabolicPoint

/-- Compatibility on the three factors of each Iwasawa decomposition. The
relative linear isomorphism is required to carry the chosen measure. -/
structure ParabolicInclusion (A : CompactInclusion X H)
    (B : ParabolicSystem X M) (C : ParabolicSystem H R) where
  chambers : B.I ≃ C.I
  levi : rationalPoints M.G →* rationalPoints R.G
  space : B.V ≃ₗ[ℝ] C.V
  measure : C.dV = B.dV.map space
  inclusion : ∀ k m, A.i ((B.P.parabolic k).chart.i m) =
    (C.P.parabolic (chambers k)).chart.i (levi m)
  unipotent : ∀ k (n : (B.P.parabolic k).chart.U),
    A.i n.val ∈ (C.P.parabolic (chambers k)).chart.U
  compact : ∀ k (x : (B.P.parabolic k).chart.K),
    A.i x.val ∈ (C.P.parabolic (chambers k)).chart.K
  projection : ∀ m, C.P.project (localHeight R.G (levi m)).toAdd =
    space (B.P.project (localHeight M.G m).toAdd)

/-- The comparison data on the neutral subgroups used in the weighted formula. -/
structure NeutralFactor (A : CompactInclusion X H) (p : Regular X.α) (q : Regular H.α) where
  image : A.point p = q
  preimage : ∀ x, A.i x ∈ neutralPoints (H.D.model q).i ↔ x ∈ neutralPoints (X.D.model p).i
  factor : CommonFactor A.i (X.D.neutral p) (H.D.neutral q)
  trivial : ∀ y, H.D.ω (factor.a y) = 1

set_option maxHeartbeats 2000000 in
/-- The same compact restriction commutes with neutral evaluation and with the
semisimple equisingular integrals for parabolic systems as in III.2.7. -/
def ParabolicRestrictionStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X H : SourceSpace F} (A : CompactInclusion X H),
    ∃ D : TestRestriction X H, D.i = A.i ∧ D.j = A.j ∧
    (∀ (p : Regular X.α) (q : Regular H.α), NeutralFactor A p q →
      D.res.dualMap (X.tests.eval p) = H.tests.eval q) ∧
    ∀ {M R : SourceSpace F} (B : ParabolicSystem X M) (C : ParabolicSystem H R),
      ParabolicInclusion A B C → ∀ (p : ParabolicPoint B) (q : ParabolicPoint C),
      NeutralFactor A p.ambient q.ambient →
      (∃ E : RegularOrbitMap D p.ambient q.ambient, E.w = p.weight ∧ E.w' = q.weight) ∧
      ∀ f : SchwartzBruhat (rationalPoints H.G),
        (Integrable (orbitalIntegrand X p.ambient p.weight (D.test f)) (X.D.neutral p.ambient).ν ↔
          Integrable (orbitalIntegrand H q.ambient q.weight f) (H.D.neutral q.ambient).ν) ∧
        p.J (D.test f) = q.J f

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.ParabolicRestrictionStatement
