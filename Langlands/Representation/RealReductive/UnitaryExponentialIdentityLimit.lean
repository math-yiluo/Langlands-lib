import Langlands.Representation.RealReductive.UnitaryCollisionMultiplierLimit
import Langlands.Representation.RealReductive.UnitaryNormalizedExponentialGerm

/-!
# Transfer of the unitary identity limit from Lie algebra to group

The linear orbital integral at zero must satisfy the collision derivative
limit and boundedness of the lower derivatives. Exponential test transport
and invariant multiplier cancellation give the group formula at the identity
with the same constant.
-/

open Filter MeasureTheory MeasureTheory.Measure Set
open Langlands.TraceFormula
open scoped ContDiff Matrix.Norms.Operator Topology

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {p : ι → ℕ}

local notation "G" => productUnitaryGroup ι n p
local notation "A" => ProductMatrices ι n
local notation "Angles" => TorusAngles ι n
local notation "D" => collisionDerivative ι n (0 : Angles)
local notation "z" => torusPoint ι n p (0 : Angles)

/-- The Lie-algebra inputs to exponential transfer at the identity. The
quotient over the identity contributes its total mass times the zero value
of the matrix test. -/
def HasUnitaryLieOrbitalIdentityLimit (μ : Measure G) (c : ℝ)
    (Mz : OrbitMeasures ι n p μ z c) (N : CompactFormMeasures ι n (0 : Angles) c) : Prop :=
  ∀ F : A → ℂ, ContDiff ℝ ∞ F → HasCompactSupport F →
    let Φ := unitaryNormalizedLieOrbital μ c F
    let L := 𝓝[{θ | unitaryLieVandermonde (θ : Angles) ≠ 0}] (0 : Angles)
    (∀ j < (collisionRoots ι n (0 : Angles)).card,
      IsBoundedUnder (· ≤ ·) L (fun θ => ‖iteratedFDeriv ℝ j Φ θ‖)) ∧
    Tendsto (D Φ) L
      (𝓝 ((-1 : ℂ) ^ noncompactCollisionCount ι n p 0 * (weylRatio ι n p 0 : ℂ) *
        D unitaryLieVandermonde 0 * (N.volume : ℂ) * (Mz.quotient univ).toReal * F 0))

omit [DecidableEq ι] in
private theorem unitaryOrbitalIntegral_zero {μ : Measure G} {c : ℝ}
    (Mz : OrbitMeasures ι n p μ z c) (f : G → ℂ) :
    orbitalIntegral z Mz.quotient f = (Mz.quotient univ).toReal * f 1 := by
  have hz : z = 1 := (torusPointHom ι n p).map_one
  have he : twistedOrbitFunction (MonoidHom.id G) z f = fun _ => f 1 := by
    funext q
    refine Quotient.inductionOn' q ?_
    intro g
    simp [hz]
  unfold orbitalIntegral twistedOrbitalIntegral
  rw [he, integral_const, Complex.real_smul]
  rfl

/-- The group orbital derivative formula at the identity follows from the
Lie-algebra derivative limit and its lower derivative bounds. -/
theorem unitaryOrbitalDerivativeLimit_at_zero_of_unitaryLieOrbitalIdentityLimit
    (μ : Measure G) [IsHaarMeasure μ] {c : ℝ} (hc : 0 < c) {f : G → ℂ}
    (hf : IsTestFunction ι n p f) (Mz : OrbitMeasures ι n p μ z c)
    (N : CompactFormMeasures ι n (0 : Angles) c)
    (hLie : HasUnitaryLieOrbitalIdentityLimit μ c Mz N) :
    ∃ Φ : Angles → ℂ,
      (∀ θ, vandermonde ι n θ ≠ 0 → ∀ M : OrbitMeasures ι n p μ (torusPoint ι n p θ) c,
        Φ θ = vandermonde ι n θ * orbitalIntegral (torusPoint ι n p θ) M.quotient f) ∧
      ContDiffOn ℝ ∞ Φ {θ | vandermonde ι n θ ≠ 0} ∧
      D (vandermonde ι n) 0 ≠ 0 ∧
      Tendsto (D Φ) (𝓝[{θ | vandermonde ι n θ ≠ 0}] 0)
        (𝓝 ((-1 : ℂ) ^ noncompactCollisionCount ι n p 0 * (weylRatio ι n p 0 : ℂ) *
          D (vandermonde ι n) 0 * (N.volume : ℂ) * orbitalIntegral z Mz.quotient f)) := by
  let Φ := unitaryNormalizedOrbital μ c f
  have hΦ := contDiffOn_unitaryNormalizedOrbital (μ := μ) (c := c) hf
  refine ⟨Φ, fun θ hθ M => unitaryNormalizedOrbital_eq hc hf hθ M, hΦ,
    collisionDerivative_vandermonde_ne_zero 0, ?_⟩
  obtain ⟨F, hF, hK, hF₀, hgerm_all⟩ := exists_unitaryNormalizedExponentialGerm hf
  let Ψ := unitaryNormalizedLieOrbital μ c F
  let a := unitaryExponentialVandermondeFactor (ι := ι) (n := n)
  let R : Set Angles := {θ | vandermonde ι n θ ≠ 0}
  let L : Filter Angles := 𝓝[R] 0
  have hL : L ≤ 𝓝 0 := nhdsWithin_le_nhds
  have hgerm : Φ =ᶠ[𝓝 (0 : Angles)] (fun θ => a θ * Ψ θ) :=
    hgerm_all.mono fun θ hθ => hθ μ c
  have hsets : L = 𝓝[{θ | unitaryLieVandermonde (θ : Angles) ≠ 0}] 0 :=
    nhdsWithin_eq_iff_eventuallyEqSet.mpr (eventuallyEqSet_iff.mpr
      eventually_unitaryVandermonde_ne_zero_iff_unitaryLieVandermonde_ne_zero)
  obtain ⟨hbound, hlim⟩ := hLie F hF hK
  rw [← hsets] at hbound hlim
  have ha : ContDiff ℝ ∞ a := contDiff_unitaryExponentialVandermondeFactor
  have ha₀ : a 0 = 1 := unitaryExponentialVandermondeFactor_zero
  have hane : ∀ᶠ θ in 𝓝 (0 : Angles), a θ ≠ 0 :=
    ha.continuous.continuousAt.eventually_ne (by rw [ha₀]; exact one_ne_zero)
  have hΨ : ∀ᶠ θ in L, ContDiffAt ℝ ∞ Ψ θ := by
    filter_upwards [hgerm.eventually_nhds.filter_mono hL, hane.filter_mono hL,
      (self_mem_nhdsWithin : R ∈ L)] with θ hθ hne hreg
    have hlocal : Φ =ᶠ[𝓝 θ] (fun x => a x * Ψ x) := hθ
    have hs : ContDiffAt ℝ ∞ Φ θ :=
      (hΦ θ hreg).contDiffAt (isOpen_unitaryRegularAngles.mem_nhds hreg)
    have hprod : ContDiffAt ℝ ∞ (fun x => a x * Ψ x) θ :=
      hs.congr_of_eventuallyEq hlocal.symm
    refine ((ha.contDiffAt.inv hne).mul hprod).congr_of_eventuallyEq ?_
    filter_upwards [ha.continuous.continuousAt.eventually_ne hne] with x hx
    change Ψ x = (a x)⁻¹ * (a x * Ψ x)
    rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul]
  have hlim' := tendsto_collisionDerivative_mul_invariant hL ha
    unitaryExponentialVandermondeFactor_permuteUnitaryAngles hΨ hbound hlim
  have hD : D Φ =ᶠ[L] D (fun θ => a θ * Ψ θ) := by
    filter_upwards [(hgerm.iteratedFDeriv ℝ
      (collisionRoots ι n (0 : Angles)).card).filter_mono hL] with θ hθ
    exact congrArg (fun T => T fun j =>
      rootDirection ι n ((collisionRoots ι n (0 : Angles)).equivFin.symm j)) hθ
  simpa only [ha₀, one_mul, collisionDerivative_unitaryLieVandermonde_zero, hF₀,
    unitaryOrbitalIntegral_zero, mul_assoc] using hlim'.congr' hD.symm

end

end Langlands.RealReductive
