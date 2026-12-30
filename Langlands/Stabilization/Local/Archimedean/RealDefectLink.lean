import Langlands.Stabilization.Local.Archimedean.RealKGeometry

/-! # The two real defects without the comparison hypothesis (IX.8.3) -/

noncomputable section
open Classical Finset Langlands.GroupScheme Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

namespace Langlands.Stabilization.Local.Archimedean

universe w r k l p z x b y u a j t

namespace RealKData
variable {A C : Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
  (D : RealKData.{w,r,k,l,p,z,x,b,y,u,a,j,t} A C W)

/-- Endoscopic minus ordinary invariant weighted integral, in a transfer presentation. -/
def defect (d : ∀ e, D.U e) : Dist C :=
  (∑ e, (D.P e).invariant (D.R e) (d e)) - D.S.ordinary (D.transfer d)

/-- The same difference for the compact integrals. -/
def compactDefect (d : ∀ e, D.U e) : Dist C :=
  (∑ e, (D.P e).row (d e)) - realComponentSum D.O (D.transfer d)

/-- The almost compact term subtracted in the definition of epsilon. -/
def thetaDefect : C.Q →ₗ[ℂ] D.V ⊥ := D.c' ⊥ - D.c ⊥

/-- Well-definedness of the endoscopic invariant integral on transferred distributions. -/
def InvariantDescends : Prop :=
  ∀ (d d' : ∀ e, D.U e), D.transfer d = D.transfer d' →
    (∑ e, (D.P e).invariant (D.R e) (d e)) = ∑ e, (D.P e).invariant (D.R e) (d' e)

/-- Compact orbital support of the difference on the component regular sets. -/
def CompactBound : Prop :=
  ∀ (f : C.Q) (p : D.K), ∃ H : Set (rationalPoints (D.O p).M.G), IsCompact H ∧
    ∀ δ ∈ (D.chart p).regular, (D.O p).M.Avoids δ H →
    ∀ d, D.transfer d = (D.chart p).embed δ → D.compactDefect d f = 0

/-- Orbital form of the link in the proof of the global definition. -/
def ComponentLink : Prop :=
  ∀ p, ∀ δ ∈ (D.chart p).regular, ∀ d, D.transfer d = (D.chart p).embed δ →
    ∀ f, D.compactDefect d f = (D.chart p).eval δ (D.thetaDefect f) + D.defect d f

end RealKData

/-- IX.8.3, generalization of IX.7.4(1) and support of the left side.
No equality of the two invariant integrals at the given pair is assumed. -/
def RealDefectLinkStatement : Prop :=
  RealGeometricComparisonStatement.{w,r,k,l,j,u,a,z,b,y} →
  RealIntegralLinkStatement → LinkExpansion.RegroupStatement.{a,l,z,b,y} →
  RealCompactIntegralStatement.{0} → RealStableIntegralStatement.{w,r,k} →
  StableOrbitalComparisonStatement.{w,r,k,0} →
  EndoscopicFamily.EndoscopicThetaStatement.{0,0,w,r,0,k,l,0} →
  RealFirstIntegralStatement.{w,r,k,l} →
  ∀ {A C : Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
    (D : RealKData.{w,r,k,l,p,z,x,b,y,u,a,j,t} A C W),
    D.Induction → D.Links →
    (∀ d f, D.compactDefect d f = D.S.row (D.transfer d) ⊥ (D.thetaDefect f) + D.defect d f) ∧
    (D.Support → D.ComponentLink ∧ (D.InvariantDescends →
      (∀ d d', D.transfer d = D.transfer d' → D.compactDefect d = D.compactDefect d') ∧
      D.CompactBound))

end Langlands.Stabilization.Local.Archimedean
