import Langlands.Stabilization.Local.SpectralMeasure

/-! # Shifts of the inversion contour away from coroot poles -/

noncomputable section
open Classical Complex MeasureTheory

namespace Langlands.Stabilization.Local.Spectral

universe u
variable {V : Type u} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}

/-- Lift a torus class and form the exponential tuple at `ν + i μ`. -/
def contour (ν : V →ₗ[ℝ] ℝ) (t : RealTorus Λ) : Torus Λ :=
  point Λ (ofRealAm.toLinearMap.comp ν + I • ofRealAm.toLinearMap.comp t.out)

/-- Coefficient at a lattice displacement. Translation acts on both the function
and the inverse exponential. -/
def shifted (σ : Measure (RealTorus Λ)) (ν : V →ₗ[ℝ] ℝ) (f : Torus Λ → ℂ) (x : Λ) : ℂ :=
  ∫ t, f (contour ν t) * monomial (-x) (contour ν t) ∂σ

/-- `w` selects a side of every genuine binomial pole. `ν` places the entire
integration torus strictly on the selected side. -/
def DeepShift (w ν : V →ₗ[ℝ] ℝ) (L : List (↥Λ × ℂ)) : Prop :=
  ∀ p ∈ L, p.2 = 0 ∨
    (0 < w p.1 ∧ ‖p.2‖ < Real.exp (ν p.1)) ∨
    (w p.1 < 0 ∧ Real.exp (ν p.1) < ‖p.2‖)

/-- Independence of shift and finiteness in every upper half-space for the
normal functional. -/
def Controlled (σ : Measure (RealTorus Λ)) (w ν ν' : V →ₗ[ℝ] ℝ) (f : Torus Λ → ℂ) : Prop :=
  shifted σ ν f = shifted σ ν' f ∧
  ∀ b : ℝ, {x : Λ | b ≤ w x ∧ shifted σ ν f x ≠ 0}.Finite

/-- The analytic coefficient assertion for the torus of VIII.1.3, including its
specialization to the affine exponential at a varying height. -/
def ShiftedCoefficientStatement : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] (Λ : AddSubgroup V), FullLattice Λ →
    ∀ (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
      (w ν ν' : V →ₗ[ℝ] ℝ) (L : List (↥Λ × ℂ)), DeepShift w ν L → DeepShift w ν' L →
    (∀ (t : RealTorus Λ), denominator L (contour ν t) ≠ 0) ∧
    (∀ (f g : Torus Λ → ℂ), g ∈ regular Λ →
      (∀ z, denominator L z ≠ 0 → f z * denominator L z = g z) → Controlled σ w ν ν' f) ∧
    ∀ (φ : AffineTorus Λ → ℂ) (y : Λ), ClearsAt φ y (denominator L) →
      let F := fun (v : V →ₗ[ℝ] ℝ) (x : Λ) => ∫ t, coefficient φ x (contour v t) ∂σ
      F ν = F ν' ∧ ∀ b : ℝ, {x : Λ | b ≤ w x ∧ F ν x ≠ 0}.Finite

end Langlands.Stabilization.Local.Spectral
