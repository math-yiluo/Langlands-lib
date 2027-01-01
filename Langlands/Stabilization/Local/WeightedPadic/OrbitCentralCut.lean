import Langlands.Stabilization.Local.WeightedPadic.OrbitChambers

/-! # Truncation modulo the full center on a single ordinary orbit -/
noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace


open HarishChandraSchwartz HarishChandraSchwartz.RationalSemistandard
open HarishChandraSchwartz.RationalSourceFourierData
attribute [local instance] dim_nonempty centerTorus_affine centerNormal rangeNormal
  quotientMeasurable quotientBorel quotientHaar_haar quotientHaar_inv

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (X : SourceSpace F)

/-- The inverse image in `G/Z^α` of the projection of `K` to `G/Z`. -/
def centralRegion (K : Set (rationalPoints X.G)) : Set (rationalPoints X.G ⧸ fixedCenter X) :=
  {q | QuotientGroup.mk (s := Subgroup.center _) q.out ∈
    (QuotientGroup.mk (s := Subgroup.center _)) '' K}

/-- The common cutoff from a compact set of representatives modulo the center. -/
def centralCut (K : Set (rationalPoints X.G)) : (rationalPoints X.G ⧸ fixedCenter X) → ℂ :=
  (centralRegion X K).indicator (fun _ => 1)

/-- Any compact truncation modulo the full center gives outer integrability
on the fixed-center quotient with uniform support for the two tests. There
is a common exhausting sequence of such truncations. -/
def OrbitCentralCut : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X : SourceSpace F),
    AdmissibleCharacter X → ∃ m : OrbitMeasure X.D.dg (fixedCenter X),
      CompactSpace (LeftQuotient ((fixedCenter X).subgroupOf (fixedCenter X))) ∧
      letI : MeasurableSpace (rationalPoints X.G ⧸ fixedCenter X) := borel _
      let e := Induction.quotientInversion (fixedCenter X)
      (∀ K : Set (rationalPoints X.G), IsCompact K →
        ∀ h f : SchwartzBruhat (rationalPoints X.G),
          ∃ C : Set (rationalPoints X.G ⧸ fixedCenter X), IsCompact C ∧
          ∀ (s : RationalSourceFourierData.{0,0} X.G)
            (t : RationalSemistandardTheta.{0,0} s.centerInclusion s.splitComponent s.quotientHaar),
            let H := fun q : rationalPoints X.G ⧸ fixedCenter X => ∫ y, star (f y) *
              ((X.D.ω q.out : ℂ) * orbitCharacter X s t h ((rationalTwist X.α).conj q.out y)) ∂X.D.dg
            Function.support (fun q => centralCut X K q * H q) ⊆ C ∧
            Integrable (fun q => centralCut X K q * H q) (m.ν.map e)) ∧
      ∃ K : ℤ → Set (rationalPoints X.G), (∀ x, IsCompact (K x)) ∧
        ∀ (x : ℤ) (C : Set (LeftQuotient (fixedCenter X))), IsCompact C →
          ∀ᶠ n : ℕ in atTop, ∀ q ∈ C, centralCut X (K (x + n • (1 : ℤ))) (e q) = 1

#check OrbitCentralCut

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
