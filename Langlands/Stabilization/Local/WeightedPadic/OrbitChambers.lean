import Langlands.Stabilization.Local.WeightedPadic.PacketKernelAdjunction
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardCharacterInversion
import Langlands.Endoscopy.Weighted.HeightSplitting

/-! # The character integral of one ordinary orbit and its chamber products -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis QuotientIntegration
open GMFamily Endoscopy.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (X : SourceSpace F)

/-- One product of scalar chamber families at a fixed spectral parameter.
The second test of the character integral enters through `c`. -/
structure ChamberProduct (M : SourceSpace F) (L : SourceLevi X M) (τ : TemperedOmega.{u} M) where
  E : Type
  [norm : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  R : Finset E
  a : Submodule ℝ E
  roots : IsRootSet R
  levi : IsLeviSpace R a
  c : Finset E → StrongDual ℝ a → Distribution (rationalPoints X.G)
  d : Finset E → StrongDual ℝ a → Distribution (rationalPoints X.G)
  family : ∀ h, IsFamily R a (fun P z => c P z h)
  dual : ∀ f, IsFamily R a (fun P z => star (d P z f))
  trace : ∀ P ∈ parabolics R a, d P 0 = τ.trace.comp (L.L.chart.constantTest X.D.ω X.D.continuous)
  face : ∀ Q ∈ faces R a, Q ≠ ∅ → ∃ (N : SourceSpace F) (B : SourceLevi X N),
    B.L.IsProper ∧ ∀ h, B.L.chart.constantTest X.D.ω X.D.continuous h = 0 →
      Tendsto (cQM R a (fun P z => c P z h) Q) (𝓝[weightRegular (leviRoots R Q) a] 0) (𝓝 0)

attribute [instance] ChamberProduct.norm ChamberProduct.inner ChamberProduct.finite

/-- The value at the auxiliary origin, before splitting the product. -/
def ChamberProduct.value {X M : SourceSpace F} {L : SourceLevi X M} {τ : TemperedOmega.{u} M}
    (B : ChamberProduct X M L τ) (h f : SchwartzBruhat (rationalPoints X.G)) : ℂ :=
  familyZeroValue B.R B.a (familyMul B.a (fun P z => B.c P z h) (fun P z => star (B.d P z f)))

/-- The spectral variable of a single term of the zero frequency. -/
structure OrbitTerm where
  T : Type
  [top : TopologicalSpace T]
  [t2 : T2Space T]
  [compact : CompactSpace T]
  [meas : MeasurableSpace T]
  [borel : BorelSpace T]
  dm : Measure T
  [finite : IsFiniteMeasure dm]
  M : SourceSpace F
  L : SourceLevi X M
  admissible : AdmissibleCharacter M
  τ : T → TemperedOmega.{u} M
  product : ∀ t, ChamberProduct X M L (τ t)
  continuous : ∀ h f, Continuous (fun t => (product t).value h f)

attribute [instance] OrbitTerm.top OrbitTerm.t2 OrbitTerm.compact OrbitTerm.meas
  OrbitTerm.borel OrbitTerm.finite

open HarishChandraSchwartz HarishChandraSchwartz.RationalSemistandard
open HarishChandraSchwartz.RationalSourceFourierData RationalSemistandard.FourierInversion
attribute [local instance] dim_nonempty centerTorus_affine centerNormal rangeNormal
  quotientMeasurable quotientBorel quotientHaar_haar quotientHaar_inv

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

/-- Ordinary normalized induced character integral, before multiplication by
`sourceWeight`. -/
def orbitCharacter (s : RationalSourceFourierData.{0,0} X.G)
    (t : RationalSemistandardTheta.{0,0} s.centerInclusion s.splitComponent s.quotientHaar)
    (h : SchwartzBruhat (rationalPoints X.G)) : rationalPoints X.G → ℂ :=
  haveI := sourceAmbientHaar_isMulRightInvariant s.reductive s.compact_isCompact
  characterOrbitIntegral s.reductive s.maximal s.generic s.compact_isCompact s.iwasawa
    s.embedding s.squareIntegrableWeight s.centerInclusion s.splitComponent s.quotientHaar
    s.compactData s.tempered s.comparison s.finiteIndex s.packets t (OrbitSelection.choose _ _ _ t)
    (rationalSchwartzOfTestFunction s.compact.isOpen s.compact_isCompact s.iwasawa s.embedding h)

/-- Spectral asymptotics for one ordinary character integral in
Waldspurger's order of the tests. -/
def OrbitChambers : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X : SourceSpace F),
    AdmissibleCharacter X → ∃ (S : Subgroup (rationalPoints X.G)) (le : S ≤ fixedCenter X)
      (m : OrbitMeasure X.D.dg S), CompactSpace (LeftQuotient (S.subgroupOf (fixedCenter X))) ∧
      ∃ (Λ : Type) (_ : AddCommGroup Λ) (v : Λ) (cut : ℕ → Λ → (rationalPoints X.G ⧸ S) → ℂ),
        letI : MeasurableSpace (rationalPoints X.G ⧸ S) := borel _
        let e := Induction.quotientInversion S
        (∀ k x (C : Set (LeftQuotient (fixedCenter X))), IsCompact C →
          ∀ᶠ n : ℕ in atTop, ∀ q, leftQuotientProjection le q ∈ C → cut k (x + n • v) (e q) = 1) ∧
        ∀ (s : RationalSourceFourierData.{0,0} X.G)
          (t : RationalSemistandardTheta.{0,0} s.centerInclusion s.splitComponent s.quotientHaar),
          ∃ (n : ℕ) (B : Fin n → OrbitTerm.{u} X),
          ∀ h f : SchwartzBruhat (rationalPoints X.G),
            let H := fun q : rationalPoints X.G ⧸ S => ∫ y, star (f y) *
              ((X.D.ω q.out : ℂ) * orbitCharacter X s t h ((rationalTwist X.α).conj q.out y)) ∂X.D.dg
            (∀ k x, Integrable (fun q => cut k x q * H q) (m.ν.map e)) ∧
            (s.fourierFamily (rationalSchwartzOfTestFunction s.compact.isOpen
              s.compact_isCompact s.iwasawa s.embedding h) t = 0 →
                ∀ i r P z, ((B i).product r).c P z h = 0) ∧
            LatticeExpansion v (fun k x => ∫ q, cut k x q * H q ∂m.ν.map e)
              (∑ i, ∫ r, ((B i).product r).value h f ∂(B i).dm)

/-- Recover the packet estimate by Fourier inversion on the component,
quotient adjunction and splitting the chamber families at zero. -/
def OrbitChamberReduction : Prop := OrbitChambers.{u} → PacketEstimate.{u}

#check OrbitChambers
#check OrbitChamberReduction

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
