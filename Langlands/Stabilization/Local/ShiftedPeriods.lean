import Langlands.Stabilization.Local.EndoscopicPeriods

/-! # Elliptic comparison on shifted contours in MW VIII.3.7 -/

noncomputable section
open Classical MeasureTheory

namespace Langlands.Stabilization.Local.EndoscopicSpectrum
open Spectral Schwartz LatticeDescent

universe u

/-- A common imaginary spectrum admits a rational continuation on the target
lattice with the same shifted coefficients on the intersection, and zero
coefficients off the source lattice. The new list of poles works simultaneously
for every direction and every sufficiently deep shift. -/
def ShiftedPeriodsStatement : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] {Λ Γ : AddSubgroup V},
    FullLattice Λ → FullLattice Γ → Multiples Γ Λ →
    ∀ {κ : Type u} (coroot : κ → V) (L : List (↥Γ × ℂ)) (f : Torus Γ → ℂ)
      (b : RealTorus Λ → ℂ), OnCorootRays coroot L →
    (∃ g ∈ regular Γ, ∀ t, denominator L t ≠ 0 → f t * denominator L t = g t) →
    (∀ μ, b (QuotientAddGroup.mk μ) = lift f (imag μ)) →
    ∃ (K : List (↥Λ × ℂ)) (F : Torus Λ → ℂ),
      OnCorootRays coroot K ∧ b = imaginaryRestriction F ∧
      (∃ g ∈ regular Λ, ∀ t, denominator K t ≠ 0 → F t * denominator K t = g t) ∧
      (∀ w ν, DeepShift w ν K → DeepShift w ν L) ∧
      ∀ (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
        (τ : Measure (RealTorus Γ)) [τ.IsAddHaarMeasure] [IsProbabilityMeasure τ]
        (w ν : V →ₗ[ℝ] ℝ), DeepShift w ν K → ∀ x : Λ,
        shifted σ ν F x = if h : x.val ∈ Γ then shifted τ ν f ⟨x.val,h⟩ else 0

end Langlands.Stabilization.Local.EndoscopicSpectrum
