import Langlands.Stabilization.Local.Weighted.Expansions.OrdinaryRestriction
import Langlands.HarmonicAnalysis.Distribution.Subspace
import Langlands.HarmonicAnalysis.SchwartzBruhatProduct

/-! # Lifting stable-kernel tests in an open product chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted.Expansions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X H : SourceSpace F}
  {D : TestRestriction X H} {S : StableSource X} {T : StableSource H}

/-- A regular stable class in the model misses the chart or has one
transverse coordinate and matching rational representatives. -/
structure StableProductChart (D : TestRestriction X H) (S : StableSource X) (T : StableSource H) where
  V : Type
  [topology : TopologicalSpace V]
  [compact : CompactSpace V]
  origin : V
  U : Set (rationalPoints H.G)
  isOpen : IsOpen U
  chart : (rationalPoints X.G × V) ≃ₜ U
  base : ∀ x, (chart (x, origin)).val = D.j x
  slice : V → TestRestriction X H
  point : ∀ a x, (slice a).j x = (chart (x, a)).val
  classes : ∀ q : Regular H.α,
    (∀ s ∈ (T.classes q).reps, ∀ h, (rationalTwist H.α).conj h s.val ∉ U) ∨
    ∃ (a : V) (p : Regular X.α) (e : ↥(S.classes p).reps ≃ ↥(T.classes q).reps),
      ∀ r, Nonempty (RegularOrbitMap (slice a) r.val (e r).val)

attribute [instance] StableProductChart.topology StableProductChart.compact

/-- Pull back a test by the first projection on the open chart, then
extend it by zero. The transverse factor is constant on the compact slice. -/
def StableProductChart.extend (C : StableProductChart D S T)
    (f : SchwartzBruhat (rationalPoints X.G)) : SchwartzBruhat (rationalPoints H.G) :=
  let one : SchwartzBruhat C.V :=
    ⟨fun _ => 1, IsLocallyConstant.const _, HasCompactSupport.of_compactSpace _⟩
  let b := SchwartzBruhat.tensor f one
  SchwartzBruhat.extendZero C.isOpen
    (b.compLeftInverse C.chart.symm C.chart C.chart.symm.continuous C.chart.continuous
      C.chart.apply_symm_apply)

/-- III.2.8(1) in the product chart, including the compact test formula. -/
def StableTestLiftStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X H : SourceSpace F)
    (D : TestRestriction X H) (S : StableSource X) (T : StableSource H)
    (C : StableProductChart D S T),
    (∀ f, D.test (C.extend f) = f ∧
      (X.tests.classOf f ∈ stableKernel X.tests (sourceRows X S) →
        H.tests.classOf (C.extend f) ∈ stableKernel H.tests (sourceRows H T))) ∧
    Function.Surjective D.res ∧
    stableKernel X.tests (sourceRows X S) ≤ (stableKernel H.tests (sourceRows H T)).map D.res

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.StableTestLiftStatement
