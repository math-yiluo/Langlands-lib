import Langlands.Stabilization.Local.Archimedean.GammaOne

/-! # The leading coefficient identity in MW IX.5.15 (2)–(4) -/

noncomputable section

open Classical Complex Filter Topology

namespace Langlands.Stabilization.Local.Archimedean

/-- The two-periodic factor in the residue, extended by zero off the integers. -/
def gammaOneParity (s : ℂ) : ℂ :=
  if h : ∃ k : ℤ, s = k then (-1 : ℂ) ^ h.choose / 2 else 0

/-- Sign of the real part, considered as a complex scalar. -/
def gammaOneSign (s : ℂ) : ℂ :=
  if 0 < s.re then 1 else if s.re < 0 then -1 else 0

/-- MW's `p`, zero at every regular point of `Γ₁`. -/
def gammaOneP (s : ℂ) : ℂ := gammaOneParity s * gammaOneSign s

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A finite set of pairs of a linear form and a shift, with no ordering of the factors. -/
abbrev GammaMonomial := Finset ((V →L[ℂ] ℂ) × ℂ)

variable {V}

/-- Product of shifted factors on the complement of the poles, totalized by `gammaOneReg`. -/
def gammaOneProduct (b : GammaMonomial V) (z : V) : ℂ :=
  ∏ a ∈ b, gammaOneReg (a.1 z + a.2)

/-- The coefficient of order `-b.card` in direction `μ`. -/
def gammaOneTop (b : GammaMonomial V) (z μ : V) : ℂ :=
  ∏ a ∈ b, gammaOneP (a.1 z + a.2) * (a.1 μ)⁻¹

variable {J : Type*} [Fintype J]

/-- The local consequence of the holomorphy and interpolation hypotheses of IX.5.15.
Only on the common regular locus is equality with the holomorphic germ required. -/
def GammaOneSelectorAt (B : J → Finset (GammaMonomial V))
    (c : J → GammaMonomial V → ℂ) (j₀ : J) (z : V) : Prop :=
  ∃ (e : J → V → ℂ) (g : V → ℂ), (∀ j, AnalyticAt ℂ (e j) z) ∧
    e j₀ z = 1 ∧ (∀ j, j ≠ j₀ → e j z = 0) ∧ AnalyticAt ℂ g z ∧
    ∀ᶠ w in 𝓝 z, (∀ j, ∀ b ∈ B j, ∀ a ∈ b, ∀ k : ℤ, k ≠ 0 → a.1 w + a.2 ≠ k) →
      g w = ∑ j, e j w * ∑ b ∈ B j, c j b * gammaOneProduct b w

/-- Residue law, directional limit and vanishing for a selected component, MW IX.5.15.
The limit computes the leading coefficient on a punctured complex line. -/
def GammaOneLeadingStatement : Prop :=
  (∀ k : ℤ, gammaOneParity k = (-1 : ℂ) ^ k / 2 ∧ gammaOneP k = gammaOneResidue k) ∧
  (∀ s : ℂ, ∀ k : ℤ, gammaOneParity (s + 2 * k) = gammaOneParity s) ∧
  (∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
      (b : GammaMonomial V) (z μ : V), (∀ a ∈ b, a.1 μ ≠ 0) →
    Tendsto (fun s : ℂ => s ^ b.card * gammaOneProduct b (z + s • μ))
      (𝓝[≠] 0) (𝓝 (gammaOneTop b z μ))) ∧
  (∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {J : Type*} [Fintype J]
      (B : J → Finset (GammaMonomial V)) (c : J → GammaMonomial V → ℂ)
      (j₀ : J) (z μ : V) (n : ℕ), 0 < n → (∀ j, ∀ b ∈ B j, b.card = n) →
      (∀ j, ∀ b ∈ B j, ∀ a ∈ b, a.1 μ ≠ 0) → GammaOneSelectorAt B c j₀ z →
    ∑ b ∈ B j₀, c j₀ b * gammaOneTop b z μ = 0)

end Langlands.Stabilization.Local.Archimedean
