import Langlands.Stabilization.Local.OrbitalExtension
import Langlands.Stabilization.Local.HeightCutoff

/-! # Height support of the coefficients of p-adic traces and weighted characters -/

noncomputable section
open Classical MeasureTheory

namespace Langlands.Stabilization.Local.WeightedPadic
open HarmonicAnalysis HarishChandraSchwartz Endoscopy.SimultaneousTransfer HeightChart
open Langlands.Stabilization.Local.Spectral

universe u v w t r q

/-- The homomorphism `ι` of imaginary tori is dual to the projection `p` of heights:
`e^{⟨ι ν, X⟩} = e^{⟨ν, p X⟩}`. -/
def DualProjection {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {E' : Type r} [AddCommGroup E'] [Module ℝ E'] {Γ : AddSubgroup E'}
    (p : Λ →+ Γ) (ι : RealTorus Γ →+ RealTorus Λ) : Prop :=
  ∀ (X : Λ) (ν : RealTorus Γ), phase X (ι ν) = phase (p X) ν

/-- Twisting a family of distributions by an imaginary character of the ambient height
multiplies its value on a test cut at ambient height `y` by the phase at `y`. -/
def CentralEquivariant {G : Type t} [Group G] [TopologicalSpace G]
    {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {E' : Type r} [AddCommGroup E'] [Module ℝ E'] {Γ : AddSubgroup E'}
    (C : HeightChart G Γ) (ι : RealTorus Γ →+ RealTorus Λ)
    (J : RealTorus Λ → SchwartzBruhat G →ₗ[ℂ] ℂ) : Prop :=
  ∀ (μ : RealTorus Λ) (ν : RealTorus Γ) (y : Γ) (f : SchwartzBruhat G),
    J (μ + ι ν) (C.compactCut (point y) f) = phase y ν * J μ (C.compactCut (point y) f)

/-- Waldspurger §6.4 (4) and the second assertion of (6) for a nonarchimedean field, for
the coefficients `∫ e^{-⟨λ,X⟩} T(λ) dσ` with the probability Haar measure `σ`.
For a continuous family of distributions on the ambient group that is equivariant under
the imaginary characters of the ambient height, the coefficient at `X` vanishes on tests
cut at an ambient height other than the projection of `X`, and multiplication by a
function of the ambient height multiplies the coefficient at `X` by its value at the
projection. For a trace on compact orbital classes of the Levi given on representatives
by the twisted trace `imaginaryTrace` of an admissible representation in the Levi height
chart, multiplication by a function of the Levi height multiplies the coefficient at `X`
by its value at `X`, and the trace is continuous in the imaginary twist. -/
def HeightSupportStatement : Prop :=
  (∀ {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
      {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
      {E' : Type r} [AddCommGroup E'] [Module ℝ E'] {Γ : AddSubgroup E'}
      (C : HeightChart G Γ) (p : Λ →+ Γ) (ι : RealTorus Γ →+ RealTorus Λ)
      (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
      (J : RealTorus Λ → SchwartzBruhat G →ₗ[ℂ] ℂ),
      FullLattice Λ → FullLattice Γ → DualProjection p ι →
      (∀ f, Continuous fun μ => J μ f) → CentralEquivariant C ι J →
      (∀ (X : Λ) (y : Γ) (f : SchwartzBruhat G), p X ≠ y →
        ∫ μ, phase (-X) μ * J μ (C.compactCut (point y) f) ∂σ = 0) ∧
      ∀ (X : Λ) (b : Γ → ℂ) (f : SchwartzBruhat G),
        ∫ μ, phase (-X) μ * J μ (C.compactCut b f) ∂σ =
          b (p X) * ∫ μ, phase (-X) μ * J μ f ∂σ) ∧
  (∀ {M : Type u} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
      [MeasurableSpace M] [BorelSpace M]
      [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
      {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
      {D : HeightChart M Λ} {κ : Type w} {O : OrbitalChart D κ}
      (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
      (dm : Measure M) [dm.IsHaarMeasure]
      {V : Type q} [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ M V) (hρ : IsAdmissible ρ) (A : Module.End ℂ V)
      (T : RealTorus Λ → O.compact.Q →ₗ[ℂ] ℂ),
      FullLattice Λ →
      (∀ μ φ, T μ (O.compact.classOf φ) =
        imaginaryTrace D.linear D.loc D.origin dm ρ hρ A μ φ) →
      (∀ (X : Λ) (b : Λ → ℂ) (φ : SchwartzBruhat M),
        ∫ μ, phase (-X) μ * T μ (O.compact.classOf (D.compactCut b φ)) ∂σ =
          b X * ∫ μ, phase (-X) μ * T μ (O.compact.classOf φ) ∂σ) ∧
      ∀ q, Continuous fun μ => T μ q)

end Langlands.Stabilization.Local.WeightedPadic
