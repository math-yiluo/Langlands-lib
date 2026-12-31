import Langlands.Endoscopy.GeometricTransfer.ArchProblemTerms
import Langlands.Endoscopy.GeometricTransfer.KLeviTerms

/-! # Common Levi rows on components of a real K-space -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
namespace Langlands.Endoscopy.GeometricTransfer
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open SimultaneousTransfer Transfer.Archimedean ArchIntegrals ArchIntegrals.SmoothProblem
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean RealStable

/-- The auxiliary group is locally compact in the rational topology, so its real
manifold model is finite dimensional. -/
def RealStable.smooth (Y : RealStable) [IsAffineHom Y.J.X.hom] : SmoothTarget ℝ := by
  let _ := rationalPoint_locallyCompactSpace ℝ Y.J
  let _ := FiniteDimensional.of_locallyCompact_manifold (rationalPoints Y.J) 𝓘(ℝ, Y.W)
  exact { H := Y.H, θ := Y.θ, J := { G := Y.J, α := Y.φ, V := Y.W }, E := Y.E, S := Y.S }

namespace KOrbital.Component
variable {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {α : G ≅ G} {β : M ≅ M}
  (c : Component α) (d : Component β)

/-- The actual smooth group underlying a component. -/
def smooth : SmoothGroup ℝ := by
  let _ := c.affine
  let _ := c.affineHom
  let _ := c.finiteType
  let _ := c.norm
  let _ := c.normedSpace
  let _ := c.charts
  let _ := c.lie
  let _ := rationalPoint_locallyCompactSpace ℝ G
  let _ := FiniteDimensional.of_locallyCompact_manifold (rationalPoints G) 𝓘(ℝ, c.V)
  exact { G := G, α := α, V := c.V }

variable (Y Z : RealStable) [IsAffineHom Y.J.X.hom] [IsAffineHom Z.J.X.hom]
  (r : c.Rows Y.E) (s : d.Rows Z.E)

/-- Factor law and measure transport for the specified component rows. -/
def Laws : Prop :=
  letI := c.affine
  letI := c.affineHom
  letI := c.finiteType
  FactorLaw r.N c.D Y.S r.b ∧ CompatibleMeasures r.N c.D Y.S

/-- Use the same norm data, test functions and orbital measures in a smooth problem. -/
def problem (a : c.Laws Y r) : Problem c.smooth Y.smooth :=
  letI := c.affineHom
  ⟨r.N, c.D, r.b, a.1, a.2⟩

/-- The component contribution can be evaluated on any transversal of the norm locus. -/
theorem contribution_eq (a : c.Laws Y r) (q : c.regular r)
    (S : (c.problem Y r a).N.Representatives Y.smooth.E q.val) (f : c.orbital.tests.Test) :
    c.contribution r q f = twistDet (c.problem Y r a).N *
      SmoothProblem.row (c.problem Y r a) q S f := by
  let U := c.problem Y r a
  let _ := c.affineHom
  let _ : FiniteDimensional ℝ Y.W := Y.smooth.J.dim
  have he := ((Transfer.Archimedean.matching c.smooth.G Y.H Y.J c.smooth.V Y.W c.smooth.α
    Y.θ Y.φ U.N U.D Y.E Y.S).2.2.2.2 U.b U.law U.measures f 0).1 q (r.R q) S (Y.T q.val) (Y.T q.val)
  change twistDet U.N * ((targetRoot q.val : ℂ) *
    transferSum (V := c.smooth.V) U.N U.D U.b q.val (r.R q) f) =
      twistDet U.N * SmoothProblem.row U q S f
  rw [he.1, transferSum, Finset.mul_sum (a := (targetRoot q.val : ℂ))]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  have hn := Complex.ofReal_ne_zero.mpr (target_pos Y.E q.val).ne'
  rw [rawFactor, ← mul_assoc (targetRoot q.val : ℂ), mul_left_comm (targetRoot q.val : ℂ),
    mul_div_cancel₀ _ hn, mul_assoc]
  rfl

/-- Absence of a rational norm, with no assumptions on the transfer factor. -/
def emptyLocus (q : c.regular r) : Prop :=
  letI := c.affineHom
  r.N.locus Y.E q.val = ∅

theorem contribution_zero (q : c.regular r) (h : c.emptyLocus Y r q) (f : c.orbital.tests.Test) :
    c.contribution r q f = 0 := by
  let _ := c.affine
  let _ := c.affineHom
  let _ := c.finiteType
  let _ := c.norm
  let _ := c.normedSpace
  let _ := c.charts
  have hz : (r.R q).reps = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    have hm := (r.R q).classes.mem ⟨x, hx⟩
    change r.N.locus Y.E q.val = ∅ at h
    rw [h] at hm
    exact hm
  change twistDet r.N * ((targetRoot q.val : ℂ) *
    transferSum (V := c.V) r.N c.D r.b q.val (r.R q) f) = 0
  rw [transferSum, hz, Finset.sum_empty, mul_zero, mul_zero]

namespace Term
variable {c d} (T : Term c d)

/-- The algebraic embedding used to form this component of the test integral. -/
abbrev chart : ArchLevi c.smooth.α d.smooth.α := T.A

/-- Use the source chart of the component term in a restriction of smooth problems. -/
def sourceChart (a : c.Laws Y r) (b : d.Laws Z s)
    (C : Transfer.Archimedean.Restriction (c.problem Y r a) (d.problem Z s b))
    (hp : C.P = T.chart.P) : SourceChart C where
  L := T.chart.L
  points m := by rw [hp]; exact T.chart.points m
  origin m := by rw [hp]; exact T.chart.origin m

/-- Compare the given component rows along a common auxiliary parabolic. -/
structure Comparison (Q : AuxiliaryParabolic Y.E Z.E) where
  upper : c.Laws Y r
  lower : d.Laws Z s
  C : Transfer.Archimedean.Restriction (c.problem Y r upper) (d.problem Z s lower)
  compatible : C.Compatible
  source : C.P = T.chart.P
  target : C.Q = Q
  inclusion : MW.LeviNorm.Inclusion Y.θ Z.θ
  align : MW.LeviNorm.Aligned (T.sourceChart Y Z r s upper lower C source).inclusion inclusion
    (d.problem Z s lower).N.chart (c.problem Y r upper).N.chart

variable {Y Z r s T} {Q : AuxiliaryParabolic Y.E Z.E}
  (H : T.Comparison Y Z r s Q)

include H in
/-- Compare the two component contributions, including the determinant of the norm chart. -/
theorem Comparison.contribution (orbit : Transfer.Archimedean.ParabolicOrbitStatement.{0})
    (p : d.regular s) (q : c.regular r) (h : Q.chart.j p.val.val = q.val.val)
    (f : c.orbital.tests.Test) :
    d.contribution s p (T.raw f) = c.contribution r q f := by
  let _ := d.affineHom
  let U := c.problem Y r H.upper
  let V := d.problem Z s H.lower
  have he := twistDet_of_alignment U V
    (T.sourceChart Y Z r s H.upper H.lower H.C H.source).closed H.align
  have hg : (show d.smooth.tests from T.raw f).val =
      H.C.P.constant U.D.ω (show c.smooth.tests from f).val := by
    rw [H.source]
    exact T.formula f
  have hj : H.C.Q.chart.j p.val.val = q.val.val := by rw [H.target]; exact h
  obtain ⟨S, hs⟩ := RowComparison.lift H.C H.compatible p q hj orbit f (T.raw f) hg (s.R p)
  rw [d.contribution_eq Z s H.lower p (s.R p), c.contribution_eq Y r H.upper q S, hs, he]

end Term
end KOrbital.Component
end Langlands.Endoscopy.GeometricTransfer
