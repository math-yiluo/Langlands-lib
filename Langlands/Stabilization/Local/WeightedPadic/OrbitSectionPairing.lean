import Langlands.Stabilization.Local.WeightedPadic.OrbitChambers
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceComponentVanishingProof

/-! # The twisted diagonal on one smooth ordinary Fourier component -/
noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace


variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F}
open HarishChandraSchwartz HarishChandraSchwartz.RationalSemistandard
open HarishChandraSchwartz.RationalSourceFourierData
attribute [local instance] dim_nonempty centerTorus_affine centerNormal rangeNormal
  quotientMeasurable quotientBorel quotientHaar_haar quotientHaar_inv

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

namespace OrbitSection

variable (s : RationalSourceFourierData.{0,0} X.G)
  (t : RationalSemistandardTheta.{0,0} s.centerInclusion s.splitComponent s.quotientHaar)

/-- Smooth coherent sections on this orbit of inducing data. -/
abbrev Space := rationalSemistandardThetaComponentSpace.{0,0} s.centerInclusion
  s.splitComponent s.quotientHaar s.compactData t

/-- The Fourier transform on compact tests with its codomain restricted to one
smooth component. -/
def transform : SchwartzBruhat (rationalPoints X.G) →ₗ[ℂ] Space (X := X) s t where
  toFun h := ⟨s.fourierFamily (rationalSchwartzOfTestFunction s.compact.isOpen
    s.compact_isCompact s.iwasawa s.embedding h) t, by
      exact WavePacketPairing.fourierFamily_mem_componentSpace_of_compact_eq s.reductive
        s.centerInclusion s.splitComponent s.quotientHaar s.compactData s.compact_isCompact
        s.iwasawa s.embedding s.maximal s.generic s.squareIntegrableWeight s.normalization
        s.tempered s.embedding_closed s.special t (s.compactData_compact t.1) _⟩
  map_add' h f := by apply Subtype.ext; simp only [map_add, Pi.add_apply]; rfl
  map_smul' a h := by apply Subtype.ext; simp only [map_smul, Pi.smul_apply, RingHom.id_apply]; rfl

/-- Product action on a smooth section, with the first variable acting on the right. -/
def action : Representation ℂ (rationalPoints X.G × rationalPoints X.G) (Space (X := X) s t) :=
  SourceForm.smoothAction (chosenLeviModel t.1) (s.compactData t.1)
    (orbitRepresentative (chosenLeviModel t.1) (s.centerInclusion t.1) (s.splitComponent t.1)
      (s.quotientHaar t.1) t.2)

/-- The scalar coefficient of the twisted diagonal, with the source Haar scale.
The second section is in the conjugate-linear slot. -/
def coefficient (v w : Space (X := X) s t) (g : rationalPoints X.G) : ℂ :=
  let dg := Plancherel.RationalDynamicSource.ambientHaar s.compact s.compact_isCompact
  (Measure.haarScalarFactor X.D.dg dg : ℂ) * ((X.D.ω g : ℂ) *
    star (GlobalForm.componentForm s.reductive s.centerInclusion s.splitComponent s.quotientHaar
      s.compactData s.comparison.presentation s.finiteIndex s.packets t
      (action (X := X) s t (rationalPoints.mapEquiv X.α g, g) v) w))

end OrbitSection

open OrbitSection

/-- Pair the normalized character integral with a test. The resulting coefficient
has a continuous realization on the quotient by the fixed center. -/
def OrbitSectionPairing : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X : SourceSpace F),
    AdmissibleCharacter X → ∀ (s : RationalSourceFourierData.{0,0} X.G)
      (t : RationalSemistandardTheta.{0,0} s.centerInclusion s.splitComponent s.quotientHaar)
      (h f : SchwartzBruhat (rationalPoints X.G)),
      let H := coefficient (X := X) s t (transform (X := X) s t h) (transform (X := X) s t f)
      (∀ g, (∫ y, star (f y) * ((X.D.ω g : ℂ) *
        orbitCharacter X s t h ((rationalTwist X.α).conj g y)) ∂X.D.dg) = H g) ∧
      Continuous (fun q : rationalPoints X.G ⧸ fixedCenter X => H q.out) ∧
      ∀ g, H (QuotientGroup.mk (s := fixedCenter X) g).out = H g

#check OrbitSectionPairing

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
