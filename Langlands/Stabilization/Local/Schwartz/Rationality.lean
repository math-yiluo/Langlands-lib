import Langlands.Stabilization.Local.Schwartz.Coefficient

/-! # Schwartz property and rationality of an orbital class given by a recursion -/

noncomputable section
open Classical MeasureTheory

namespace Langlands.Stabilization.Local.Schwartz

open Spectral HarmonicAnalysis Endoscopy.SimultaneousTransfer

universe u v w t r

variable {V : Type u} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}

/-- The restriction of a function on the complex torus to the imaginary torus,
`μ ↦ F(iμ)`. -/
def imaginaryRestriction (F : Torus Λ → ℂ) (μ : RealTorus Λ) : ℂ :=
  F (contour 0 μ)

/-- A rational function on the complex torus whose polar hyperplanes have equations
`e^{⟨λ, x⟩} = c` with `x` a nonzero lattice point on a coroot ray: for some list `L` of such
pairs `(x, c)`, the product of `F` with `denominator L` is a regular function off the zeros
of the denominator. -/
def IsCorootRational {κ : Type u} (coroot : κ → V) (F : Torus Λ → ℂ) : Prop :=
  ∃ L : List (↥Λ × ℂ), OnCorootRays coroot L ∧
    ∃ g ∈ regular Λ, ∀ z, denominator L z ≠ 0 → F z * denominator L z = g z

/-- The input of VIII.1.8 on `φ^G̃_M̃(f)`: the coefficients are the Fourier coefficients
of the restriction to the imaginary torus of a coroot-rational function, and that
restriction is smooth. -/
def IsWeightedFourier (σ : Measure (RealTorus Λ)) {κ : Type u} (coroot : κ → V)
    (c : Λ → ℂ) : Prop :=
  ∃ F : Torus Λ → ℂ, IsCorootRational coroot F ∧ TorusSmooth (imaginaryRestriction F) ∧
    torusCoefficient σ (imaginaryRestriction F) = c

variable {M : Type v} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
  [LocallyCompactSpace M] [TotallyDisconnectedSpace M]

/-- Assertion (2) of VIII.1.8 for one linear form: the function `λ̃ ↦ I(π̃, λ̃, q)` on the
imaginary torus is the restriction of a coroot-rational function. -/
def HasRationalSpectrum {D : HeightChart M Λ} {ι : Type w} (O : OrbitalChart D ι)
    {κ : Type u} (coroot : κ → V) (T : O.compact.Q →ₗ[ℂ] ℂ) (q : O.almost.Q) : Prop :=
  ∃ F : Torus Λ → ℂ, IsCorootRational coroot F ∧
    classSpectralFunction O T q = imaginaryRestriction F

/-- One step of the recursion, for one linear form: if `p` satisfies the input on
`φ^G̃_M̃(f)` and each `q j` has rapidly decreasing coefficients and a rational spectral
function, then so does `p - ∑ j, q j`. -/
def RationalityStepStatement : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}, FullLattice Λ →
    ∀ (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
      {M : Type v} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
      [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
      {D : HeightChart M Λ} {ι : Type w} (O : OrbitalChart D ι)
      {κ : Type u} (coroot : κ → V) (T : O.compact.Q →ₗ[ℂ] ℂ)
      (p : O.almost.Q) {n : ℕ} (q : Fin n → O.almost.Q),
      IsWeightedFourier σ coroot (classCoefficient O T p) →
      (∀ j, RapidlyDecreasing (classCoefficient O T (q j)) ∧
        HasRationalSpectrum O coroot T (q j)) →
      RapidlyDecreasing (classCoefficient O T (p - ∑ j, q j)) ∧
        HasRationalSpectrum O coroot T (p - ∑ j, q j)

/-- Assertions (1) and (2) of VIII.1.8 for an extension `U` to almost compact tests that
satisfies the recursion `U(f) = Φ(f) - ∑ j, R j f` on compact tests, where `Φ(f)` satisfies
the input on `φ^G̃_M̃(f)` and each `R j f` satisfies (1) and (2). -/
def RecursionRationalityStatement : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}, FullLattice Λ →
    ∀ (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
      {M : Type v} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
      [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
      {D : HeightChart M Λ} {ι : Type w} (O : OrbitalChart D ι)
      {κ : Type u} (coroot : κ → V) (𝒯 : Set (O.compact.Q →ₗ[ℂ] ℂ))
      {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
      {A : Type r} [AddCommGroup A] (C : HeightChart G A) (U : C.ac →ₗ[ℂ] O.almost.Q)
      (Φ : SchwartzBruhat G → O.almost.Q) {n : ℕ} (R : Fin n → SchwartzBruhat G → O.almost.Q),
      (∀ f, U (C.includeTest f) = Φ f - ∑ j, R j f) →
      (∀ f, ∀ T ∈ 𝒯, IsWeightedFourier σ coroot (classCoefficient O T (Φ f))) →
      (∀ f j, IsSchwartzClass O 𝒯 (R j f) ∧ ∀ T ∈ 𝒯, HasRationalSpectrum O coroot T (R j f)) →
      ∀ f, IsSchwartzClass O 𝒯 (U (C.includeTest f)) ∧
        ∀ T ∈ 𝒯, HasRationalSpectrum O coroot T (U (C.includeTest f))

/-- Assertions (1) and (2) of VIII.1.8: the recursion step for one linear form and its
form for an extension to almost compact tests. -/
def RationalityStatement : Prop :=
  RationalityStepStatement.{u, v, w} ∧ RecursionRationalityStatement.{u, v, w, t, r}

end Langlands.Stabilization.Local.Schwartz
