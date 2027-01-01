import Langlands.Stabilization.Local.EllipticPairing
import Langlands.Endoscopy.GeometricTransfer.Localization

/-! # Local tests for the separation argument of MW X.3.5 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 3500
open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Local.EllipticProbes

open GroupScheme Endoscopy.SimultaneousTransfer Weighted EllipticPairing
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {G : SourceSpace F} {t : LocalTriplet G}
  (S : Family t) {Z T : Type} [TopologicalSpace Z] [TopologicalSpace T]
  (Q : OrbitParameter G.α Z) (R : OrbitParameter G.α T)

/-- The coordinate for cutting off rational classes can differ from the
semisimple parameter used to impose the exceptional restriction. -/
def label (i : S.I) (a : ↥(S.P i).E) : T :=
  R.value ((S.P i).L.L.ambient a.val).val

def excluded (i : S.I) : Set T :=
  {u | (∃ x, Q.value x ∈ Twisted.exceptional t Q.value ∧ R.value x = u) ∨
    (∃ j, j ≠ i ∧ u ∈ Set.range (label S R j)) ∨
    (i = S.m ∧ ∃ j, ¬ (S.P j).above (S.P S.m) ∧
      ∃ p : (S.P j).L.L.regular, R.value ((S.P j).L.L.ambient p).val = u)}

/-- Conditions on class coordinates, measures and ordinary orbital values. -/
structure Charts : Prop where
  coherent : ∀ i, (S.P i).M.D.Coherent
  ordinary : ∀ i f, IsLocallyConstant ((S.P i).constant S.laws f)
  embedded : ∀ i, IsEmbedding (label S R i)
  avoids : ∀ i, ∀ a : ↥(S.P i).E, (S.P i).M.tests.eval a.val.val ≠ 0 →
    label S R i a ∉ closure (excluded S Q R i)
  finite : ∀ i, IsLocallyFiniteMeasure (S.P i).measure
  positive : ∀ i, (S.P i).measure.IsOpenPosMeasure

def Statement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G : SourceSpace F} {t : LocalTriplet G}
    (S : Family t) {Z T : Type} [TopologicalSpace Z] [TopologicalSpace T]
    [T2Space Z] [ZeroDimensionalSpace Z] [ZeroDimensionalSpace T]
    (Q : OrbitParameter G.α Z) (R : OrbitParameter G.α T),
    Charts S Q R →
    (∀ i, ∀ a : ↥(S.P i).E, (S.P i).M.tests.eval a.val.val ≠ 0 →
      ∃ f : G.tests.Q, (S.P i).constant S.laws f a = 1) ∧
    S.probes Q.value

#check Charts
#check Statement

end Langlands.Stabilization.Local.EllipticProbes
