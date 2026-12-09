import Langlands.Representation.RealReductive.UnitaryCartan.WeylClasses
import Langlands.Representation.Whittaker.Spherical

/-!
# Completeness of the Schur functions on the compact torus

For the diagonal torus of `∏_{i ∈ ι} U(n)` in angle coordinates `θ : ι × Fin n → ℝ`, this file
defines the value at `θ` of the Schur function of a family of integral weights
(`torusSchurValue`), through the Jacobi–Trudi determinant, and the period box
`[0, 2π)^{ι × Fin n}` (`unitaryAngleBox`). It states (`TorusSchurCompletenessStatement`) that an
integrable Weyl-invariant function on the box all of whose Schur coefficients vanish is zero
almost everywhere on the box. It does not prove the statement.
-/

namespace Langlands.RealReductive

open MeasureTheory

noncomputable section

variable (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ)

/-- The period box `[0, 2π)^{ι × Fin n}` of the angle coordinates. -/
def unitaryAngleBox : Set (TorusAngles ι n) :=
  Set.pi Set.univ fun _ => Set.Ico 0 (2 * Real.pi)

variable {n} in
/-- The last entry `μ_{n-1}` of a weight `μ : Fin n → ℤ`, and `0` when `n = 0`; for a
non-increasing `μ` it is the smallest entry. -/
def torusLastWeight (μ : Fin n → ℤ) : ℤ :=
  if h : 0 < n then μ ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ else 0

/-- The Schur function of the weights `λ_i` (each non-increasing in the intended use) at the
angles `θ`: the product over `i` of `(∏_a z_{i a}) ^ m_i · s_{λ_i - m_i}(z_i)`, with
`z_{i a} = circlePoint (θ (i, a))`, `m_i = torusLastWeight (λ i)`, and `s_μ` the Jacobi–Trudi
determinant `jacobiTrudi ℂ μ`. -/
def torusSchurValue (lam : ι → Fin n → ℤ) (θ : TorusAngles ι n) : ℂ :=
  ∏ i, (∏ a : Fin n, circlePoint (θ (i, a))) ^ torusLastWeight (lam i) *
    MvPolynomial.eval (fun a : Fin n => circlePoint (θ (i, a)))
      (Langlands.GeneralLinear.Spherical.jacobiTrudi ℂ
        fun a => lam i a - torusLastWeight (lam i))

/-- **Completeness of the Schur functions on the torus.** A function `h` on the angle
coordinates that is integrable on the period box, invariant under the Weyl permutations of the
angles in each factor, and orthogonal on the box to the Schur function of every family of
non-increasing integral weights, vanishes almost everywhere on the box. -/
def TorusSchurCompletenessStatement : Prop :=
  ∀ h : TorusAngles ι n → ℂ, IntegrableOn h (unitaryAngleBox ι n) →
    (∀ (w : UnitaryWeylGroup ι n) (θ : TorusAngles ι n), h (permuteUnitaryAngles w θ) = h θ) →
    (∀ lam : ι → Fin n → ℤ, (∀ i, Antitone (lam i)) →
      ∫ θ in unitaryAngleBox ι n, h θ * starRingEnd ℂ (torusSchurValue ι n lam θ) = 0) →
    h =ᵐ[volume.restrict (unitaryAngleBox ι n)] 0

end

end Langlands.RealReductive
