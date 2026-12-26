import Langlands.Stabilization.Local.Archimedean.RhoFamily

/-! # Poles and residues of MW's function `Γ₁` (IX.5.4, IX.5.15)

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.5.4, printed
p. 1070, define `Γ₁(s) = ¼ (ψ(s/2) + ψ(-s/2) - ψ((1+s)/2) - ψ((1-s)/2))` with `ψ = Γ'/Γ`
(`gammaOne` of `Langlands.Stabilization.Local.Archimedean.RhoFamily`), note that `Γ₁` is even, and
in IX.5.15, printed p. 1086, use that its poles are the nonzero integers `k`, with residue
`p(k) = (-1)^k sgn(k) / 2`.

Mathlib's `Complex.digamma` takes the value `0` at the poles of `Γ`, so `gammaOne` is not the
holomorphic function `Γ₁` at `0`, where `Γ₁` has a removable singularity. The function
`gammaOneReg` is written with the shifted values `ψ(1 ± s/2) = ψ(±s/2) + (±s/2)⁻¹`; it agrees with
`gammaOne` off the even integers, is holomorphic off the nonzero integers, and is `log 2` at `0`. -/

noncomputable section

open Complex Filter Topology

namespace Langlands.Stabilization.Local.Archimedean

/-- `¼ (ψ(1 + s/2) + ψ(1 - s/2) - ψ((1+s)/2) - ψ((1-s)/2))`, the holomorphic function `Γ₁` off the
nonzero integers. -/
def gammaOneReg (s : ℂ) : ℂ :=
  (digamma (s / 2 + 1) + digamma (-s / 2 + 1) - digamma ((1 + s) / 2) - digamma ((1 - s) / 2)) / 4

/-- MW's residue `p(k) = (-1)^k sgn(k) / 2` of `Γ₁` at an integer `k` (IX.5.15). -/
def gammaOneResidue (k : ℤ) : ℂ := (-1 : ℂ) ^ k.natAbs * (k.sign : ℂ) / 2

/-- The properties of `Γ₁` used in MW IX.5.4 and IX.5.15:
* `Γ₁(-s) = Γ₁(s)`;
* off the even integers `gammaOne` equals `gammaOneReg`;
* `gammaOneReg` is holomorphic at every point that is not a nonzero integer, and
  `gammaOneReg 0 = log 2`;
* at every nonzero integer `k`, `(s - k) Γ₁(s)` tends to `p(k)` as `s → k`, `s ≠ k`. -/
def GammaOneStatement : Prop :=
  (∀ s : ℂ, gammaOne (-s) = gammaOne s) ∧
  (∀ s : ℂ, (∀ k : ℤ, s ≠ 2 * k) → gammaOne s = gammaOneReg s) ∧
  AnalyticOnNhd ℂ gammaOneReg {s : ℂ | ∀ k : ℤ, k ≠ 0 → s ≠ k} ∧
  gammaOneReg 0 = Complex.log 2 ∧
  (∀ k : ℤ, k ≠ 0 →
    Tendsto (fun s : ℂ => (s - k) * gammaOne s) (𝓝[≠] (k : ℂ)) (𝓝 (gammaOneResidue k)))

end Langlands.Stabilization.Local.Archimedean
