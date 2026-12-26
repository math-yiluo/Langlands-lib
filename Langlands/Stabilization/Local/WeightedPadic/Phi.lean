import Langlands.Stabilization.Local.OrbitalExtension
import Langlands.Stabilization.Local.SpectralMeasure

/-! # The map `φ_M̃` to almost compact invariant tests in p-adic height charts -/

noncomputable section
open Classical MeasureTheory

namespace Langlands.Stabilization.Local.WeightedPadic
open HarmonicAnalysis HarishChandraSchwartz Endoscopy.SimultaneousTransfer HeightChart
open Langlands.Stabilization.Local.Spectral

universe u v w t r s

section Coefficient

variable {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}

/-- The Fourier coefficient at a lattice point for a measure on the imaginary torus.
With the probability Haar measure this is `mes(i𝒜*)⁻¹ ∫ T(λ) e^{-⟨λ,X⟩} dλ`. -/
def heightCoefficient (σ : Measure (RealTorus Λ)) (T : RealTorus Λ → ℂ) (X : Λ) : ℂ :=
  ∫ μ, phase (-X) μ * T μ ∂σ

end Coefficient

variable {M : Type u} [Group M] [TopologicalSpace M]
    {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {D : HeightChart M Λ} {ι : Type w}

/-- Twisted traces on compact invariant classes of the Levi and weighted characters on
compact tests of the ambient group, along the imaginary twists of the Levi height. -/
structure WeightedSpectrum (O : OrbitalChart D ι) (G : Type t) [Group G] [TopologicalSpace G]
    (I : Type s) where
  trace : I → RealTorus Λ → O.compact.Q →ₗ[ℂ] ℂ
  weighted : I → RealTorus Λ → SchwartzBruhat G →ₗ[ℂ] ℂ

namespace WeightedSpectrum

variable {O : OrbitalChart D ι} {G : Type t} [Group G] [TopologicalSpace G] {I : Type s}
    (S : WeightedSpectrum O G I) (σ : Measure (RealTorus Λ))

/-- The coefficient `I^M̃(π̃_i, X, ·)` on compact classes of the Levi. -/
def traceCoefficient (i : I) (X : Λ) (q : O.compact.Q) : ℂ :=
  heightCoefficient σ (fun μ => S.trace i μ q) X

/-- The coefficient `J^G̃_M̃(π̃_i, X, ·)` on compact tests of the ambient group. -/
def weightedCoefficient (i : I) (X : Λ) (f : SchwartzBruhat G) : ℂ :=
  heightCoefficient σ (fun μ => S.weighted i μ f) X

/-- Waldspurger §6.4 (4) on compact tests: the coefficient at `X` sees only the height
slice at `X`. -/
def TraceSupport : Prop :=
  ∀ (i : I) (X : Λ) (b : Λ → ℂ) (φ : SchwartzBruhat M),
    S.traceCoefficient σ i X (O.compact.classOf (D.compactCut b φ)) =
      b X * S.traceCoefficient σ i X (O.compact.classOf φ)

/-- Theorem 5.5 with injectivity in Theorem 6.1: the traces separate compact classes.
The traces are continuous in the imaginary twist. -/
def TraceSeparates : Prop :=
  (∀ i q, Continuous fun μ => S.trace i μ q) ∧
    ∀ q : O.compact.Q, (∀ i μ, S.trace i μ q = 0) → q = 0

/-- Continuity in the imaginary twist on each compact test, as supplied by smoothness
in Waldspurger §6.4, p. 133. This gives integrability of each phased weighted character. -/
def WeightedContinuous : Prop :=
  ∀ i (f : SchwartzBruhat G), Continuous fun μ => S.weighted i μ f

variable {A : Type r} [AddCommGroup A]

/-- Waldspurger §6.4 (6) on compact tests, with `p` the projection of heights to the
ambient group. -/
def WeightedSupport (C : HeightChart G A) (p : Λ → A) : Prop :=
  ∀ (i : I) (X : Λ) (b : A → ℂ) (f : SchwartzBruhat G),
    S.weightedCoefficient σ i X (C.compactCut b f) = b (p X) * S.weightedCoefficient σ i X f

/-- The conclusion of the Paley–Wiener step (7)–(9) of Waldspurger §6.4: each finite height
localization of the coefficients of a weighted character is realized by a compact test of
the Levi, at a level depending only on the level of the input. -/
def LocalizedRealization : Prop :=
  ∀ K : CompactOpenSubgroup G, ∃ L : CompactOpenSubgroup M,
    ∀ f : SchwartzBruhat G, IsBiInvariant K.toSubgroup f →
    ∀ b : Λ → ℂ, (Function.support b).Finite →
      ∃ φ : SchwartzBruhat M, IsBiInvariant L.toSubgroup φ ∧
        ∀ i X, S.traceCoefficient σ i X (O.compact.classOf φ) =
          S.weightedCoefficient σ i X f * b X

variable [IsTopologicalGroup M] [T2Space M] [LocallyCompactSpace M]
    [TotallyDisconnectedSpace M]

/-- The coefficient `I^M̃(π̃_i, X, ·)` on almost compact classes, through the compact
component at height `X`. -/
def almostTraceCoefficient (i : I) (X : Λ) (x : O.almost.Q) : ℂ :=
  S.traceCoefficient σ i X (O.component X x)

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G]

/-- The coefficient `J^G̃_M̃(π̃_i, X, ·)` on almost compact tests, through the compact
slice at the ambient height of `X`. -/
def almostWeightedCoefficient (C : HeightChart G A) (p : Λ → A) (i : I) (X : Λ)
    (f : C.ac) : ℂ :=
  S.weightedCoefficient σ i X (C.slice (p X) f)

/-- The defining identity `I^M̃(π̃, X, φ_M̃ f) = J^G̃_M̃(π̃, X, f)` on almost compact tests. -/
def Represents (C : HeightChart G A) (p : Λ → A) (Φ : C.ac →ₗ[ℂ] O.almost.Q) : Prop :=
  ∀ f i X, S.almostTraceCoefficient σ i X (Φ f) = S.almostWeightedCoefficient σ C p i X f

/-- The map `φ_M̃`, selected using unique existence. -/
def weightedCharacterPhi (C : HeightChart G A) (p : Λ → A)
    (h : ∃! Φ, S.Represents σ C p Φ) : C.ac →ₗ[ℂ] O.almost.Q :=
  h.exists.choose

end WeightedSpectrum

open WeightedSpectrum in
/-- Waldspurger §6.4, proposition and (9), (10), in height charts: unique existence of
`φ_M̃` on almost compact tests from the localized realization of weighted characters, the
formula for its orbital evaluations under height cutoffs, uniform level, agreement with
each localization, and cutoff extension of orbital integrals and weighted coefficients. -/
def WeightedCharacterPhiStatement : Prop :=
  ∀ {M : Type u} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
    {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {D : HeightChart M Λ} {ι : Type w} {O : OrbitalChart D ι}
    {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {A : Type r} [AddCommGroup A] (C : HeightChart G A) (p : Λ → A)
    {I : Type s} (S : WeightedSpectrum O G I)
    (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ],
    FullLattice Λ →
    S.TraceSupport σ → S.TraceSeparates → S.WeightedContinuous → S.WeightedSupport σ C p →
    S.LocalizedRealization σ →
    (∃! Φ, S.Represents σ C p Φ) ∧
    ∀ h : ∃! Φ, S.Represents σ C p Φ,
      let Φ := S.weightedCharacterPhi σ C p h
      -- (10): multiplication of the input by a function of the ambient height
      (∀ (f : C.ac) (b : A → ℂ) (g : C.ac), g.val = C.cut b f.val →
        ∀ j : ι, O.almost.eval j (Φ g) = b (p (O.ht j)) * O.almost.eval j (Φ f)) ∧
      -- uniform level of representatives
      (∀ K : CompactOpenSubgroup G, ∃ L : CompactOpenSubgroup M,
        ∀ f : C.ac, IsBiInvariant K.toSubgroup f.val →
          ∃ φ : D.ac, IsBiInvariant L.toSubgroup φ.val ∧ O.almost.classOf φ = Φ f) ∧
      -- (9): every localization of a compact test agrees with the cut of `φ_M̃`
      (∀ (f : SchwartzBruhat G) (b : Λ → ℂ) (φ : SchwartzBruhat M),
        (∀ i X, S.traceCoefficient σ i X (O.compact.classOf φ) =
          S.weightedCoefficient σ i X f * b X) →
        ∀ j : ι, O.compact.eval j (O.compact.classOf φ) =
          b (O.ht j) * O.almost.eval j (Φ (C.includeTest f))) ∧
      -- cutoff extension of the orbital forms and of the weighted coefficients
      (∀ (j : ι) (b : Λ → ℂ) (f : D.ac) (g : SchwartzBruhat M),
        b (O.ht j) = 1 → g.val = D.cut b f.val → O.value j g = O.almost.orbital j f) ∧
      (∀ (i : I) (X : Λ) (b : A → ℂ) (f : C.ac) (g : SchwartzBruhat G),
        b (p X) = 1 → g.val = C.cut b f.val →
          S.weightedCoefficient σ i X g = S.almostWeightedCoefficient σ C p i X f)

end Langlands.Stabilization.Local.WeightedPadic
