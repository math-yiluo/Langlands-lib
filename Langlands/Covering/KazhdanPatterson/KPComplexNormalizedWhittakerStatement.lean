import Langlands.Covering.KazhdanPatterson.KPComplexJacquetFunctionalEquationStatement

/-!
# The normalized Whittaker functional over `ℂ` does not vanish (Kazhdan–Patterson, §II.2)

In the proof of Corollary II.2.4 (printed p. 122), Kazhdan and Patterson reduce the description of
the singularities to the following assertion at a complex place: for `ω` whose real exponent lies in
the closure of the dominant Weyl chamber, the functional

`f ↦ Γ^n_ℂ(ω)⁻¹ ∏_{α > 0} L_ℂ(|·|_ℂ ω^n_α) ⟨λ₁, f⟩`

on `V(ω)` is not zero, where `Γ^n_ℂ(ω) = ∏_{α > 0} ∏_{j=1}^{n-1} L_ℂ(ω_α |·|_ℂ^{j/n})` (printed
p. 121) and `λ₁` is the continued Jacquet integral of §I.6. They refer to Shahidi, *Whittaker models
for real groups*, §2. Over `ℂ` the cover splits and `V(ω)` is a principal series of `GL_r(ℂ)`, so the
assertion is stated for these, in the conventions of
`Langlands.Covering.KazhdanPatterson.KPComplexJacquetFunctionalEquationStatement`.

It defines

* `kpComplexMetaplecticGammaFactor n k s`, the factor `Γ^n_ℂ(ω)`;
* `kpComplexMetaplecticLProduct n k s`, the product `∏_{α > 0} L_ℂ(|·|_ℂ ω^n_α)`;
* `kpComplexNormalizedWhittakerFactor n k s`, the quotient of the second by the first;
* `kpComplexClosedDominantRegion r`, the parameters `s` with `Re(sᵢ - sⱼ) ≥ 0` for `i < j`;
* `KPComplexNormalizedWhittakerStatement`, the assertion.

The statement is not proved here.
-/

noncomputable section

open Filter Topology
open scoped Manifold

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

/-- Kazhdan and Patterson's `Γ^n_ℂ(ω) = ∏_{α > 0} ∏_{j=1}^{n-1} L_ℂ(ω_α |·|_ℂ^{j/n})` (printed
p. 121) for `ω = (χᵢ)` with `χᵢ = kpComplexCharacter (k i) (s i)`. For `α = (i, j)`, `i < j`, the
character `ω_α |·|_ℂ^{j'/n}` is `(z/|z|)^{kᵢ-kⱼ} |z|_ℂ^{sᵢ-sⱼ+j'/n}`. -/
def kpComplexMetaplecticGammaFactor (n : ℕ) {r : ℕ} (k : Fin r → ℤ) (s : Fin r → ℂ) : ℂ :=
  ∏ p ∈ (Finset.univ : Finset (Fin r × Fin r)).filter (fun p => p.1 < p.2),
    ∏ j ∈ Finset.Ico 1 n,
      kpComplexLFactor (k p.1 - k p.2) (s p.1 - s p.2 + (j : ℂ) / (n : ℂ))

/-- The product `∏_{α > 0} L_ℂ(|·|_ℂ ω^n_α)`. For `α = (i, j)`, `i < j`, the character
`|·|_ℂ ω^n_α` is `(z/|z|)^{n(kᵢ-kⱼ)} |z|_ℂ^{1+n(sᵢ-sⱼ)}`. -/
def kpComplexMetaplecticLProduct (n : ℕ) {r : ℕ} (k : Fin r → ℤ) (s : Fin r → ℂ) : ℂ :=
  ∏ p ∈ (Finset.univ : Finset (Fin r × Fin r)).filter (fun p => p.1 < p.2),
    kpComplexLFactor ((n : ℤ) * (k p.1 - k p.2)) (1 + (n : ℂ) * (s p.1 - s p.2))

/-- The normalizing factor `Γ^n_ℂ(ω)⁻¹ ∏_{α > 0} L_ℂ(|·|_ℂ ω^n_α)` of the functional in the proof
of Corollary II.2.4 (printed p. 122). -/
def kpComplexNormalizedWhittakerFactor (n : ℕ) {r : ℕ} (k : Fin r → ℤ) (s : Fin r → ℂ) : ℂ :=
  (kpComplexMetaplecticGammaFactor n k s)⁻¹ * kpComplexMetaplecticLProduct n k s

/-- The closure of the dominant region: the parameters `s` with `Re(sᵢ - sⱼ) ≥ 0` for `i < j`. -/
def kpComplexClosedDominantRegion (r : ℕ) : Set (Fin r → ℂ) :=
  {s | ∀ i j : Fin r, i < j → 0 ≤ (s i - s j).re}

/-- The assertion in the proof of Corollary II.2.4 of Kazhdan and Patterson (printed p. 122): for
every `n ≥ 1`, every `r`, every `k ∈ ℤ^r`, every meromorphic continuation `Λ` of the Jacquet
integral in the flat families for `k` and every `s₀` in the closure of the dominant region, there
are a flat family `F` and a number `c ≠ 0` such that
`Γ^n_ℂ(ω_s)⁻¹ ∏_{α > 0} L_ℂ(|·|_ℂ (ω_s)^n_α) · Λ s (F s)` tends to `c` as `s → s₀` through every
domain of holomorphy `U` of `s ↦ Λ s (F s)`. -/
def KPComplexNormalizedWhittakerStatement : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (r : ℕ) (k : Fin r → ℤ)
    (Λ : (Fin r → ℂ) → (Langlands.GeneralLinear r ℂ → ℂ) →ₗ[ℂ] ℂ),
    IsKPComplexJacquetContinuation k Λ →
    ∀ s₀ ∈ kpComplexClosedDominantRegion r,
      ∃ F : (Fin r → ℂ) → Langlands.GeneralLinear r ℂ → ℂ, IsKPComplexFlatFamily k F ∧
        ∃ c : ℂ, c ≠ 0 ∧
          ∀ U : Set (Fin r → ℂ),
            Langlands.Analysis.Meromorphic.IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ)
                (fun s => Λ s (F s)) U →
              Tendsto (fun s => kpComplexNormalizedWhittakerFactor n k s * Λ s (F s))
                (𝓝[U] s₀) (𝓝 c)

end Langlands.KazhdanPatterson
