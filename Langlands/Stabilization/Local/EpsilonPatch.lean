import Langlands.Stabilization.Local.EpsilonGerm
import Langlands.Stabilization.Local.CompactThetaExtension
import Mathlib.Topology.Separation.Regular

/-! # Patching compact representatives of the defect, MW VIII.4.4 -/

noncomputable section
open Classical Filter Topology

namespace Langlands.Stabilization.Local.Epsilon
open Endoscopy.SimultaneousTransfer Endoscopy.Weighted.OrbitalGerm Weighted HarmonicAnalysis

universe u v w z

/-- Semisimple parameters of the regular orbits and their representatives
on the twisted space in group coordinates. Orbital forms depend only on the
test along the corresponding fibre. -/
structure Parameters (M : LeviChart.{u,v,w}) {Y : Type z} [TopologicalSpace Y]
    (p : M.Index → Y) where
  invariant : M.G → Y
  continuous : Continuous invariant
  fibre : ∀ (i : M.Index) (f g : SchwartzBruhat M.G),
    (∀ x, invariant x = p i → f x = g x) → M.orb.value i f = M.orb.value i g
  height : Y → M.A
  loc : IsLocallyConstant height
  factor : ∀ i, M.orb.ht i = height (p i)

/-- Existence on the regular locus with prescribed class at infinity modulo
compact classes. `D` is the defect at one fixed input. -/
def PatchStatement : Prop :=
  ∀ (M : LeviChart.{u,v,w}) {Y : Type z} [TopologicalSpace Y] [ZeroDimensionalSpace Y]
    (p : M.Index → Y), Parameters M p →
  ∀ (E : Set Y) (V : Set M.Index), regularSpan M.orb.compact V ≤ supportedOn M.orb.compact p E →
  ∀ (D : Module.Dual ℂ (Dist M.orb.compact)) (x : M.orb.almost.Q),
    (∀ y, ∃ φ : M.orb.compact.Q, ∀ᶠ γ in equisingularNear M.orb.compact p {y} E, D γ = γ φ) →
    (∃ K : Set Y, IsCompact K ∧ ∀ i ∈ V, p i ∉ K → D (M.orb.compact.eval i) = M.orb.almost.eval i x) →
    ∃ c : M.orb.compact.Q, ∀ i ∈ V,
      D (M.orb.compact.eval i) = M.orb.almost.eval i (x + M.orb.ofCompact c)

/-- Uniqueness of an almost compact class from a detecting regular locus. -/
def DetectionStatement : Prop :=
  ∀ (M : LeviChart.{u,v,w}) {Y : Type z} [TopologicalSpace Y] (p : M.Index → Y) (V : Set M.Index),
    (∀ y, Detects M.orb.compact (regularNear M.orb.compact p {y}) V) →
    ∀ x x' : M.orb.almost.Q, (∀ i ∈ V, M.orb.almost.eval i x = M.orb.almost.eval i x') → x = x'

def EpsilonPatchStatement : Prop :=
  (OrdinaryShalikaLaws.{u,w,z} → PatchStatement.{u,v,w,z}) ∧
  (QuotientStatement.{u,w} → DetectionStatement.{u,v,w,z})

end Langlands.Stabilization.Local.Epsilon
