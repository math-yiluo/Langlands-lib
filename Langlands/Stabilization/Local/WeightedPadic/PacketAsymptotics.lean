import Langlands.Stabilization.Local.WeightedPadic.KernelAsymptotics
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardDegreeZeroKernel
import Mathlib.Algebra.Group.AddChar

/-! # Truncation of one ordinary Plancherel summand -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (X : SourceSpace F)

/-- A first-slot projection with its test for visibility. -/
structure Projection where
  value : SchwartzBruhat (rationalPoints X.G) → rationalPoints X.G → ℂ
  visible : SchwartzBruhat (rationalPoints X.G) → Prop

section Fourier
open HarishChandraSchwartz HarishChandraSchwartz.RationalSemistandard
open HarishChandraSchwartz.RationalSourceFourierData
attribute [local instance] dim_nonempty centerTorus_affine centerNormal rangeNormal
  quotientMeasurable quotientBorel quotientHaar_haar quotientHaar_inv

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- One literal summand in unquotiented ordinary Fourier inversion, with its
source weight. Visibility means the Fourier section is nonzero. -/
def IsPacket (P : Projection X) : Prop :=
  ∃ (s : RationalSourceFourierData.{0,0} X.G)
    (t : RationalSemistandardTheta.{0,0} s.centerInclusion s.splitComponent s.quotientHaar),
    ∀ h, ∃ ψ : rationalSemistandardThetaComponentSpace.{0,0} s.centerInclusion s.splitComponent
      s.quotientHaar s.compactData t,
      ψ.val = s.fourierFamily (rationalSchwartzOfTestFunction s.compact.isOpen
        s.compact_isCompact s.iwasawa s.embedding h) t ∧
      (P.visible h ↔ ψ.val ≠ 0) ∧
      P.value h = (GlobalSynthesis.sourceWeight s.reductive s.comparison.presentation
        s.compact s.compact_isCompact t.1 : ℂ) •
        GlobalSynthesis.componentPacket s.reductive s.centerInclusion s.splitComponent
          s.quotientHaar s.compactData s.comparison.presentation s.finiteIndex s.packets t ψ
end Fourier

/-- Realize the ordinary Fourier resolution on the given rational points,
with an index in the universe of the field. -/
def OrdinaryResolution : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X : SourceSpace F),
    ∃ (I : Type) (P : I → Projection X), (∀ i, IsPacket X (P i)) ∧
      ∀ h, ∃ s : Finset I, (∀ i ∉ s, ¬(P i).visible h) ∧
        ∀ y, h y = ∑ i ∈ s, (P i).value h y

/-- The integral in the group variable, after resolving the conjugated test. -/
def packetKernel (P : Projection X) (h f : SchwartzBruhat (rationalPoints X.G))
    (q : LeftQuotient (fixedCenter X)) (y : rationalPoints X.G) : ℂ :=
  star (P.value h y) * weightedOrbit (rationalTwist X.α) y (fixedCenter_le X y) X.D.ω f q

/-- On each mesh use genuine polynomials in additive coordinates. The
frequencies in the sum are distinct from the trivial character. -/
def LatticeExpansion {Λ : Type} [AddCommGroup Λ] (v : Λ) (J : ℕ → Λ → ℂ) (z : ℂ) : Prop :=
  ∃ c : ℕ → ℂ, Tendsto c atTop (𝓝 z) ∧ ∀ k,
    ∃ (d : ℕ) (Y : Λ →+ (Fin d → ℂ)) (p : MvPolynomial (Fin d) ℂ)
      (n : ℕ) (χ : Fin n → AddChar Λ ℂ) (Q : Fin n → MvPolynomial (Fin d) ℂ),
      MvPolynomial.eval 0 p = c k ∧ (∀ i, χ i ≠ 1) ∧
      ∀ x : Λ, Tendsto (fun m : ℕ =>
        let y := x + m • v
        J k y - (MvPolynomial.eval (Y y) p + ∑ i, χ i y * MvPolynomial.eval (Y y) (Q i)))
        atTop (𝓝 0)

/-- A measured family of finite tensor expansions, with descent in one
of the two slots for each tensor. -/
structure Fiber where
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
  pair : T → SchwartzBruhat (rationalPoints X.G) → SchwartzBruhat (rationalPoints X.G) → ℂ
  continuous : ∀ h f, Continuous (fun t => pair t h f)
  tensor : ∀ t, ∃ (n : ℕ) (a b : Fin n → Distribution (rationalPoints X.G)),
    (∀ h f, pair t h f = ∑ j, star (a j h) * b j f) ∧
    ∀ j, b j = (τ t).trace.comp (L.L.chart.constantTest X.D.ω X.D.continuous) ∨
      ∃ (N : SourceSpace F) (R : SourceLevi X N), R.L.IsProper ∧
        ∃ w : Distribution (rationalPoints N.G),
          a j = w.comp (R.L.chart.constantTest X.D.ω X.D.continuous)

attribute [instance] Fiber.top Fiber.t2 Fiber.compact Fiber.meas Fiber.borel Fiber.finite

/-- Asymptotics of each single orbit contribution for common cutoffs. -/
def PacketEstimate : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X : SourceSpace F),
    AdmissibleCharacter X → ∃ (S : Subgroup (rationalPoints X.G)) (le : S ≤ fixedCenter X)
      (m : OrbitMeasure X.D.dg S), CompactSpace (LeftQuotient (S.subgroupOf (fixedCenter X))) ∧
      ∃ (Λ : Type) (_ : AddCommGroup Λ) (v : Λ) (κ : ℕ → Λ → LeftQuotient S → ℂ),
        (∀ k x (C : Set (LeftQuotient (fixedCenter X))), IsCompact C →
          ∀ᶠ n : ℕ in atTop, ∀ q, leftQuotientProjection le q ∈ C → κ k (x + n • v) q = 1) ∧
        ∀ P : Projection X, IsPacket X P → ∃ (n : ℕ) (D : Fin n → Fiber.{u} X),
          ∀ h f,
            let K := fun q => packetKernel X P h f (leftQuotientProjection le q)
            let H := fun q => ∫ y, K q y ∂X.D.dg
            (∀ q, Integrable (K q) X.D.dg) ∧
            (∀ k x, Integrable (fun q => κ k x q * H q) m.ν) ∧
            (¬P.visible h → ∀ i t, (D i).pair t h f = 0) ∧
            LatticeExpansion v (fun k x => ∫ q, κ k x q * H q ∂m.ν)
              (∑ i, ∫ t, (D i).pair t h f ∂(D i).dm)

/-- Assemble all visible ordinary packets in the two-test formula. -/
def PacketReduction : Prop :=
  OrdinaryResolution → PacketEstimate.{u} → TruncatedSpectralFormula.{u}

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
