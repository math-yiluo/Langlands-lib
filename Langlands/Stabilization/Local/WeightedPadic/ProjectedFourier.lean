import Langlands.Stabilization.Local.SpectralMeasure

/-! # Localized weighted characters along an induced family are trigonometric polynomials -/

noncomputable section
open Classical MeasureTheory

namespace Langlands.Stabilization.Local.WeightedPadic
open Langlands.Stabilization.Local.Spectral

universe u v w t

/-- Waldspurger §6.4 (8) for a nonarchimedean field, in Fourier coefficients.
Let `W` on the imaginary torus of the heights `ΓL` of `L` be a finite combination
`∑ d_m K_m` of absolutely convergent Fourier series `K_m = ∑ c_m(Y) e^{⟨ν,Y⟩}`, such that for
each `m` with `d_m ≠ 0` the coefficients of `K_m` are supported where a second projection
`q'_m` of heights takes values in a finite set, and the pair `(q, q'_m)` is injective, `q`
being the projection to the heights `Λ` of `M` with dual homomorphism of tori `ι`. Then for
every finitely supported `b` on `Λ`, the function `ν ↦ ∑_X b(X) ∫ e^{-⟨λ,X⟩} W(ν+ιλ) dσ`
is the trigonometric polynomial with coefficients `b(q Y) ∑_m d_m c_m(Y)`. -/
def ProjectedFourierStatement : Prop :=
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {EL : Type v} [AddCommGroup EL] [Module ℝ EL] {ΓL : AddSubgroup EL}
    (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
    (q : ΓL →+ Λ) (ι : RealTorus Λ →+ RealTorus ΓL)
    {R : Type w} [Fintype R] {B : R → Type t} [∀ m, AddCommGroup (B m)]
    (q' : ∀ m, ΓL →+ B m) (d : R → ℂ) (c : R → ΓL → ℂ) (S : ∀ m, Finset (B m))
    (W : RealTorus ΓL → ℂ) (b : Λ → ℂ),
    FullLattice Λ → FullLattice ΓL →
    (∀ (Y : ΓL) (μ : RealTorus Λ), phase Y (ι μ) = phase (q Y) μ) →
    (∀ m, Summable fun Y => ‖c m Y‖) →
    (∀ ν, W ν = ∑ m, d m * ∑' Y, c m Y * phase Y ν) →
    (∀ m Y, d m ≠ 0 → c m Y ≠ 0 → q' m Y ∈ S m) →
    (∀ m, d m ≠ 0 → Function.Injective fun Y => (q Y, q' m Y)) →
    (Function.support b).Finite →
    (Function.support fun Y => b (q Y) * ∑ m, d m * c m Y).Finite ∧
      ∀ ν : RealTorus ΓL,
        ∑ᶠ X, b X * ∫ μ, phase (-X) μ * W (ν + ι μ) ∂σ =
          ∑ᶠ Y, b (q Y) * (∑ m, d m * c m Y) * phase Y ν

end Langlands.Stabilization.Local.WeightedPadic
