import Langlands.Stabilization.Geometric.LocalCentralTransfer

/-! # Supplementary values from a corrected comparison row -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm Local Local.Weighted Ordinary.Local
open Langlands.Global Endoscopy.Global AlgebraicGeometry.PointTopology
open scoped Endoscopy.SimultaneousTransfer.PointInstances
open AuxiliaryHeight HarishChandraSchwartz TraceFormula.Ordinary
attribute [local instance] SourceCentre.testGroup

variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [CharZero k] {X M : SourceSpace k}
  {L : SourceLevi X M} {C₀ : SourceCentre M} {G : SourceCentre X}
  {Z₀ J : Type} {T : TranslatedUnipotent X Z₀ J}
  {t : LocalTriplet X} {C : ComparisonInputs t L}
  {P : ComparisonDomain} {Q : GermPairDomain}
  {e : SourceCentre.Inclusion G C₀ L}

namespace SourceCentre
open Local.HeightChart SourceHeight
attribute [local instance] twistedPointTotallyDisconnected

/-- A correction and a compact row for the comparison sum minus the invariant integral.
The comparison sum here is `C.E.integral C.stable`. -/
structure ComparisonCorrection (e : Inclusion G C₀ L) (H : SourceHeight M)
    (T : TranslatedUnipotent X Z₀ J) (C : ComparisonInputs t L) where
  θ : G.zeroTests T →ₗ[ℂ] C₀.tests
  c : G.zeroTests T → L.L.regular → ℂ
  compact : e.CompactRow H (G.zeroTests T) c
  regular : ∀ f (p : L.L.regular),
    weightedDefect C (H.ordinary.row p.val) (G.inputAt L p.val f.val) +
      H.ordinary.eval p.val (C₀.values (θ f)) = c f p

namespace ComparisonCorrection

variable {H : SourceHeight M}

/-- Subtract the two modified rows after the lower terms have cancelled. -/
def of_modification
    (m : OrdinaryCompactModification L.L.regular (G.zeroTests T) C₀.tests
      (fun p => (C₀.orbitals H.ordinary).orbital p.val))
    (ho : ∀ f p, m.I f p = C.invariant.integral (M.tests.eval p.val) (G.inputAt L p.val f.val))
    (he : ∀ f p, m.IE f p = C.E.integral C.stable (M.tests.eval p.val) (G.inputAt L p.val f.val))
    (bo : e.CompactRow H (G.zeroTests T) m.Ihat)
    (be : e.CompactRow H (G.zeroTests T) m.IhatE) :
    ComparisonCorrection e H T C where
  θ := m.correction
  c := m.supplementary
  compact := be.sub bo
  regular f p := by
    have h := m.add_eval_correction f p
    rw [he, ho] at h
    exact h

variable (b : ComparisonCorrection e H T C)

include b in
theorem regularData (f : G.zeroTests T) :
    C₀.RegularData L.L.regular (fun p => G.ordinaryValue H T C (M.tests.eval p) f) :=
  b.compact.uncorrected H.ordinary (weightedDefect C) b.θ
    (C₀.ordinary_compatible H) b.regular f

set_option maxHeartbeats 800000 in
/-- Interpolate the comparison on the source without imposing vanishing
on induced arguments. The empty family imposes no cuspidality conditions. -/
theorem realization (hZ : Function.Surjective e.lift)
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L)
    (dev : OnPriorTriplets (PairedDevelopments P Q) t.kind t.dimSC)
    (regular : RegularEquisingularStatement)
    (rows : ∀ c, OrdinaryGermRows T C P Q (H.centre c)) :
    ∃! ρ, ∃ κ, C₀.Realizes (A := G.zeroTests T) H.ordinary
      (R := fun _ : Empty => M) (fun j => Empty.elim j) L (G.ordinaryValue H T C) b.θ ρ κ := by
  exact G.existsUnique_projected C₀ H e hZ H.ordinary
    (R := fun _ : Empty => M) (fun j => Empty.elim j) (G.zeroTests T)
    (weightedDefect C) b.θ (selectedHeight_section (twistedHeight M.α) C₀.Z)
    (C₀.ordinary_compatible H) (Evaluations.ordinary_separates L H)
    (G.ordinary_germs_of_rows H ih dev regular rows) b.c b.compact b.regular
    (fun _ j => Empty.elim j)

end ComparisonCorrection
end SourceCentre

namespace SupplementaryDatum

variable {F : Type} [Field F] [NumberField F] {E : Setting F} {d : E.Datum}
  {v : FinitePlace F} {i : C.E.Idx} (a : SupplementaryDatum d v (C.E.levi i))
  {B R : Type} [AddCommGroup B] [AddCommGroup R]
  {H : AuxiliaryHeight (C.E.levi i).Y B} {Z : FullCentre (C.E.levi i).Y}
  {D : HeightChart (rationalPoints (C.E.levi i).Y.J) R}
  [TotallyDisconnectedSpace (rationalPoints (C.E.levi i).Y.J)]
  (h : H.HeightComparison D) (π : AuxiliaryProjection L G (C.E.levi i) H Z)
  {K : Type*} {laws : DescentLaws.{0}} (des : K → IndividualDescent laws P C i H.fibres)
  {V : StableSpace k} {A' : TargetLevi V (C.E.levi i).Y}
  (N : MatchingLevi L (C.E.levi i) A')
  (m : StableCompactModification N.points (G.zeroTests T) H.orbital (fun p => H.eval p.val))
  {IE U : stableGeom (C.E.levi i).Y →ₗ[ℂ] Dist X.tests}

set_option maxHeartbeats 1200000 in
/-- Pull back the negative of the comparison at each height. The source
compact row supplies both singular representatives and the central law. -/
theorem elliptic_formula_of_comparison
    (b : SourceCentre.ComparisonCorrection e π.source T C) (surj : Function.Surjective e.lift)
    (A : ArthurIndividualData (C.E.ambient i) t.dimSC)
    (hm : A.Matched (C.stable i)) (eqs : A.Equations C.invariant.integral IE U)
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L)
    (dev : OnPriorTriplets (PairedDevelopments P Q) t.kind t.dimSC)
    (regular : RegularEquisingularStatement)
    (rows : ∀ c, OrdinaryGermRows T C P Q (π.source.centre c))
    (tr : N.MatchesCentre C₀ Z)
    (smooth : IsLocallyConstant Z.ζ) (hc : Z.CompactFibres D)
    (row : ∀ f (p : N.points), m.Sr f p =
      regularAt (e := C.E.levi i) H (π.input T) U f p.val)
    (low : m.LowerPlacements (C.E.levi i)) (r : π.CompactRow T m)
    (hZ : Function.Surjective π.lift) (hz : Z.Z ≤ centralPoints (C.E.levi i).Y.H) :
    (d.localize (.inr v)).IsElliptic ∧
      Nonempty (a.Corrected T h π U m (H.cuspidal laws (fun j => (des j).levi))) := by
  obtain ⟨ρ, ⟨κ, hr⟩, _⟩ := b.realization surj ih dev regular rows
  exact a.elliptic_formula_of_local T h π des m A hm eqs ih
    (fun f => (a.representatives_of_comparison (P := π) A hm eqs hr f).localize N.points)
    (separates_of_dense N.dense) smooth hc row low r hZ hz
    (a.theta_mem_of_transfer T π N h m A hm eqs tr b.regularData smooth hc row low r)

end SupplementaryDatum
end Langlands.Stabilization.Geometric
