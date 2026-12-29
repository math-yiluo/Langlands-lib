import Langlands.Stabilization.Local.Weighted.Expansions.TransferRestriction

/-! # Restricting stable auxiliary tests to the inner fibre -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open QuotientIntegration HarmonicAnalysis MeasureTheory
open scoped _root_.CategoryTheory.MonObj Endoscopy.SimultaneousTransfer.PointInstances

set_option maxHeartbeats 1800000 in
/-- Fibre inclusions on the downstairs and auxiliary groups, with compatible
central characters and the common measure factor on each regular orbit. -/
structure AuxiliaryFibre {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (Y Z : StableSpace F) where
  base : rationalPoints Y.H → rationalPoints Z.H
  closed : _root_.Topology.IsClosedEmbedding base
  j : rationalPoints Y.J → rationalPoints Z.J
  embedding : _root_.Topology.IsClosedEmbedding j
  project : ∀ x, Z.E.project (j x) = base (Y.E.project x)
  center : rationalPoints Y.E.C.toGrp →* rationalPoints Z.E.C.toGrp
  central : ∀ c x, j (Y.E.includeCenter c * x) = Z.E.includeCenter (center c) * j x
  character : ∀ c, Z.S.χ (center c) = Y.S.χ c
  i : rationalPoints Y.H →* rationalPoints Z.H
  continuous : Continuous i
  point : Regular Y.φ → Regular Z.φ
  image : ∀ p, (point p).val = j p.val
  conjugate : ∀ p x, j (Y.S.action.act x p.val) = Z.S.action.act (i x) (point p).val
  geometric : ∀ p, j '' {x | geometricConjugate Y.φ p.val x} =
    {z | geometricConjugate Z.φ (point p).val z}
  neutral : ∀ p x, i x ∈ neutralPoints (Z.S.projection (point p)).i ↔
    x ∈ neutralPoints (Y.S.projection p).i
  factor : ∀ p, CommonFactor i (Y.S.measures p) (Z.S.measures (point p))
  disc : ∀ p, sqrtDiscriminant Y.θ (Y.E.project p.val) =
    sqrtDiscriminant Z.θ (Z.E.project (point p).val)

set_option maxHeartbeats 1800000 in
/-- The restriction with the specified inverse character descends to the
stable quotient and intertwines the regular stable evaluations. -/
def AuxiliaryFibreStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {Y Z : StableSpace F}
    (A : AuxiliaryFibre Y Z),
    ∃ (pull : Z.E.testSpace Z.S.χ →ₗ[ℂ] Y.E.testSpace Y.S.χ)
      (res : Z.tests.Q →ₗ[ℂ] Y.tests.Q),
      (∀ f x, (pull f).val x = f.val (A.j x)) ∧
      (∀ f, res (Z.tests.classOf f) = Y.tests.classOf (pull f)) ∧
      (∀ p f, Y.S.normalized Y.s p (pull f) = Z.S.normalized Z.s (A.point p) f) ∧
      ∀ p v, Y.tests.eval p (res v) = Z.tests.eval (A.point p) v

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.AuxiliaryFibreStatement
