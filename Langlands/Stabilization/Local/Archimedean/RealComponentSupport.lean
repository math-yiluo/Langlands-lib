import Langlands.Stabilization.Local.Archimedean.RealEndoscopicIntegral

/-! # Compactness from the real K-space orbital comparison (MW IX.7.4) -/

noncomputable section
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Analysis
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean

namespace Langlands.Stabilization.Local.Archimedean
open WeightedReal Weighted

universe w r k l x u z

/-- Disjointness from the twisted saturation of a compact set, in the
coordinates of `HasRealOrbitalBound`. -/
def RealLevi.Avoids (M : RealLevi) {D : Submodule ℂ (M.smoothTest →ₗ[ℂ] ℂ)}
    (δ : D) (H : Set (rationalPoints M.G)) : Prop :=
  Disjoint (orbitalTestSupport δ.val)
    {x | ∃ y, ∃ t ∈ H, x = (rationalTwist M.α).conj y t}

variable {A C : Tests.{0,0}} {K : Type u} (O : K → RealComponent A C)

/-- A component projection, the inclusion of compact classes and evaluation
by cutoffs. `regular` is the part regular relative to the ambient group.
`extend` is the support detection premise for this smaller set. -/
structure RealComponentChart (Z : Type z) [AddCommGroup Z] [Module ℂ Z] (p : K) where
  proj : Z →ₗ[ℂ] (O p).M.Iac
  j : (O p).M.tests.Q →ₗ[ℂ] (O p).M.Iac
  inc : (O p).M.Includes j
  source : ∀ x, realSourceForm (O p).M.V (O p).M.D x (O p).M.orbital ∈ (O p).D
  eval : (O p).D → Z →ₗ[ℂ] ℂ
  cutoff : ∀ q, (O p).M.EvaluatedBy (proj q) (fun δ => eval δ q)
  regular : Set (O p).D
  embed : (O p).D → Dist A
  here : ∀ δ ∈ regular, (O p).dist (embed δ) = δ
  away : ∀ δ ∈ regular, ∀ t, t ≠ p → (O t).dist (embed δ) = 0
  extend : ∀ q H, IsCompact H → (∀ δ ∈ regular, (O p).M.Avoids δ H → eval δ q = 0) →
    HasRealOrbitalBound (O p).M.α (fun δ => eval δ q)

variable {O} {Z : Type z} [AddCommGroup Z] [Module ℂ Z]

/-- Compact in each component, for the finite set of components of a K-space. -/
def realCompactClasses (R : ∀ p, RealComponentChart O Z p) : Submodule ℂ Z :=
  ⨅ p, (LinearMap.range (R p).j).comap (R p).proj

/-- A transfer decomposition can be chosen to avoid prescribed compact
sets on the endoscopic Levis away from a compact set on the component. -/
def RealComponentChart.Matches {p : K} (R : RealComponentChart O Z p)
    {W : Type k} [Group W] [TopologicalSpace W] {J : Type x} [Fintype J]
    (E : J → WeightedTransfer A W) (U : ∀ i, Submodule ℂ (Dist (E i).target))
    (P : ∀ i, RealIntegralDatum.{w,r,k,l} (E i).target C W) : Prop :=
  ∀ H : ∀ i, Set (rationalPoints (P i).M.G), (∀ i, IsCompact (H i)) →
    ∃ B, IsCompact B ∧ ∀ δ ∈ R.regular, (O p).M.Avoids δ B →
      ∃ d : ∀ i, U i, leviTransferSum E U d = R.embed δ ∧
        ∀ i, (P i).M.Avoids ((P i).dist (d i)) (H i)

/-- The compactness deduction after (1) in IX.7.4, for the actual compact
ordinary and first endoscopic integrals. -/
def RealComponentSupportStatement : Prop :=
  RealCompactIntegralStatement.{0} → RealStableIntegralStatement.{w,r,k} →
  StableOrbitalComparisonStatement.{w,r,k,0} →
  EndoscopicFamily.EndoscopicThetaStatement.{0,0,w,r,0,k,l,0} →
  RealFirstIntegralStatement.{w,r,k,l} → RealSupportDetectionStatement →
  ∀ {A C : Tests.{0,0}} {K : Type u} [Fintype K] (O : K → RealComponent A C)
    {Z : Type z} [AddCommGroup Z] [Module ℂ Z] (R : ∀ p, RealComponentChart O Z p)
    {W : Type k} [Group W] [TopologicalSpace W] {J : Type x} [Fintype J]
    (E : J → WeightedTransfer A W) (U : ∀ i, Submodule ℂ (Dist (E i).target))
    (P : ∀ i, RealIntegralDatum.{w,r,k,l} (E i).target C W),
    (∀ p, (O p).N.Bounded) → (∀ p, (R p).Matches E U P) →
    ∀ (f : C.Q) (q : Z), (∀ p, (R p).proj q ∈ (O p).M.finiteClasses) →
    (∀ p, ∀ δ ∈ (R p).regular, ∀ d : ∀ i, U i, leviTransferSum E U d = (R p).embed δ →
      (∑ i, (P i).row (d i) f) - realComponentSum O ((R p).embed δ) f = (R p).eval δ q) →
    q ∈ realCompactClasses R

end Langlands.Stabilization.Local.Archimedean
