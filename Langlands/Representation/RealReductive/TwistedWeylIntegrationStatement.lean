import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs

/-!
# The Weyl integration formula for twisted conjugation at a compact twisted torus

For `GL_n(ℂ)`, the involution `θ(g) = σ(g)⁻¹` of a Hermitian form `σ(X) = J X* J` and a point
`δ₀ ∈ U(n)` with regular semisimple norm, let `T` be the twisted centralizer of `δ₀`. The
integral over `GL_n(ℂ)` of a continuous function supported in the twisted conjugates of the
regular part of `T δ₀` is the integral over `T` of its integrals over the twisted classes of
the points `t δ₀`, with the Jacobian `|det(1 − Ad(t δ₀ ⋊ θ) | 𝔤/𝔱)|` and divided by the number
of points of `T δ₀` in each class; and the same holds on `U(n)` with `𝔨/𝔱` and twisted
conjugacy under `U(n)`. For `θ = 1` this is the part of Harish-Chandra's integration formula
at a compact Cartan subgroup; it is a geometric input of the computation of the twisted
orbital integrals of Lefschetz functions.
-/

noncomputable section

namespace Langlands.RealReductive

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.TraceFormula MeasureTheory

attribute [local instance] ClozelRealPlace.complexGroup_borelSpace

set_option autoImplicit false

/-- **Weyl integration for twisted conjugation.** Let `σ(X) = J X* J` with `J` Hermitian,
`θ(g) = σ(g)⁻¹` (`σ.inverseUnits`), `N t = t θ(t)` (`σ.twistedNorm t`), `δ₀ ∈ U(n)` with
`N δ₀` regular semisimple, `T = {x | x⁻¹ δ₀ θ(x) = δ₀}` its twisted centralizer with Lie
algebra `𝔱` (`twistedCentralizerLie σ δ₀`), `dt` a Haar measure on `T` and `μG` a Haar measure
on `GL_n(ℂ)`. For `t ∈ T` let `D(t)` be the absolute value of the coefficient of `X^{dim 𝔱}`
in the characteristic polynomial of `1 − Ad(t δ₀ ⋊ θ) = 1 + σ.twistLinear (t δ₀)` on the real
Lie algebra `𝔤 = M_n(ℂ)` (at the regular points `|det(1 − Ad(t δ₀ ⋊ θ) | 𝔤/𝔱)|`), and `w(t)`
the number of `s ∈ T` with `s δ₀` twisted conjugate to `t δ₀` under `GL_n(ℂ)`. Then for every
continuous compactly supported `f` whose support lies in the twisted conjugates of the points
`t δ₀` with `N(t δ₀)` regular,
`dt(T) ∫ f dμG = ∫_T D(t) w(t)⁻¹ ∫ f(x⁻¹ t δ₀ θ(x)) dμG(x) dt`.
On `K = U(n)`, with a Haar measure `μK`, `𝔨 = {X | X + X* = 0}`, `D_K(t)` the absolute value of
the coefficient of `X^{dim 𝔱}` in the characteristic polynomial of the restriction `A_t` of
`1 + σ.twistLinear (t δ₀)` to `𝔨`, and `w_K(t)` the number of `s ∈ T` with `s δ₀` twisted
conjugate to `t δ₀` under `K`, the same identity holds for every `f` continuous on `K` whose
support in `K` lies in the twisted `K`-conjugates of the points `t δ₀` with `N(t δ₀)` regular:
`dt(T) ∫_K f dμK = ∫_T D_K(t) w_K(t)⁻¹ ∫_K f(y⁻¹ t δ₀ θ(y)) dμK(y) dt`. -/
def TwistedWeylIntegrationStatement (n : ℕ) : Prop :=
  ∀ (σ : AlgebraInvolution ℝ (MatrixAlgebra n)) (J : Matrix (Fin n) (Fin n) ℂ), star J = J →
    (∀ X : MatrixAlgebra n, σ X () = J * star (X ()) * J) →
  ∀ δ₀ : ComplexGroup n, δ₀ ∈ (compactInvolution n).unitary →
    ClozelRealPlace.IsRegular (σ.twistedNorm δ₀) →
  ∀ (dt : Measure (twistedCentralizer σ.inverseUnits δ₀)), dt.IsHaarMeasure →
  (∀ (μG : Measure (ComplexGroup n)), μG.IsHaarMeasure →
    ∀ f : ComplexGroup n → ℂ, Continuous f → HasCompactSupport f →
      tsupport f ⊆ {g | ∃ t : twistedCentralizer σ.inverseUnits δ₀,
        ClozelRealPlace.IsRegular (σ.twistedNorm ((t : ComplexGroup n) * δ₀)) ∧
          IsTwistedConjugate ⊤ σ.inverseUnits ((t : ComplexGroup n) * δ₀) g} →
      ((dt Set.univ).toReal : ℂ) * (∫ g, f g ∂μG) =
        ∫ t, (((|(LinearMap.id + σ.twistLinear ((t : ComplexGroup n) * δ₀)).charpoly.coeff
              (Module.finrank ℝ (twistedCentralizerLie σ δ₀))| /
            (Nat.card {s : twistedCentralizer σ.inverseUnits δ₀ //
              IsTwistedConjugate ⊤ σ.inverseUnits ((s : ComplexGroup n) * δ₀)
                ((t : ComplexGroup n) * δ₀)} : ℝ) : ℝ) : ℂ) *
          (∫ x, f (x⁻¹ * ((t : ComplexGroup n) * δ₀) * σ.inverseUnits x) ∂μG)) ∂dt) ∧
  (∀ (μK : Measure (compactInvolution n).unitary), μK.IsHaarMeasure →
    ∀ (A : twistedCentralizer σ.inverseUnits δ₀ →
      (LinearMap.ker (LinearMap.id + (compactInvolution n).linear) →ₗ[ℝ]
        LinearMap.ker (LinearMap.id + (compactInvolution n).linear))),
      (∀ t X, ((A t X : LinearMap.ker (LinearMap.id + (compactInvolution n).linear)) :
          MatrixAlgebra n) =
        (X : MatrixAlgebra n) + σ.twistLinear ((t : ComplexGroup n) * δ₀) (X : MatrixAlgebra n)) →
    ∀ f : ComplexGroup n → ℂ, Continuous (fun k : (compactInvolution n).unitary => f k) →
      tsupport (fun k : (compactInvolution n).unitary => f k) ⊆
        {k | ∃ t : twistedCentralizer σ.inverseUnits δ₀,
          ClozelRealPlace.IsRegular (σ.twistedNorm ((t : ComplexGroup n) * δ₀)) ∧
            IsTwistedConjugate (compactInvolution n).unitary σ.inverseUnits
              ((t : ComplexGroup n) * δ₀) k} →
      ((dt Set.univ).toReal : ℂ) * (∫ k, f k ∂μK) =
        ∫ t, (((|(A t).charpoly.coeff (Module.finrank ℝ (twistedCentralizerLie σ δ₀))| /
            (Nat.card {s : twistedCentralizer σ.inverseUnits δ₀ //
              IsTwistedConjugate (compactInvolution n).unitary σ.inverseUnits
                ((s : ComplexGroup n) * δ₀) ((t : ComplexGroup n) * δ₀)} : ℝ) : ℝ) : ℂ) *
          (∫ y : (compactInvolution n).unitary,
            f ((y : ComplexGroup n)⁻¹ * ((t : ComplexGroup n) * δ₀) *
              σ.inverseUnits (y : ComplexGroup n)) ∂μK)) ∂dt)

end Langlands.RealReductive
