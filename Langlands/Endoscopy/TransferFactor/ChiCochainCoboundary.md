# The coboundary of the χ-data cochain `r_p` (Langlands–Shelstad, Lemma 2.5.A)

Module `Langlands.Endoscopy.TransferFactor.ChiCochainCoboundary`. It imports
`Langlands.Endoscopy.TransferFactor.DeltaIIITwo` (for `dualAct`), and through it
`Langlands.Endoscopy.TransferFactor.ChiEmbedding` (for `tensorPoint`, `IsWeilChiDatum`,
`IsChiChoice` and `chiCochain`).

## Source

R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987),
219–271:

- §2.1 and the last displayed formula of §2.5 (p. 17 of the PDF): for a gauge `p` on the
  roots, the 2-cocycle `t_p(σ, τ) = ∏ (-1)^λ` in `ℂ^× ⊗ X^*(T)`, the product over the roots
  `λ` with `p(λ) > 0`, `p(σ⁻¹λ) < 0` and `p(τ⁻¹σ⁻¹λ) > 0`.
- §2.4, Lemma 2.4.A: for two gauges `p`, `q`, the cochain `s_{p/q}` has coboundary `t_p / t_q`.
- §2.5, Lemma 2.5.A (p. 16 of the PDF, proof on pp. 17–18): the cochain `r_p` built from χ-data
  and the choices of (2.5) has coboundary `∂ r_p = t_p`.

## Definition

`gaugeTwoCocycle ρ pair R p σ τ` is `t_p(σ, τ)` for a finite set `R ⊆ X` and a gauge `p`, given
by the set of `β` where it takes the value `1`:

    ∏ β ∈ R with p β ∧ ¬ p (ρ σ⁻¹ β) ∧ p (ρ (σ * τ)⁻¹ β), tensorPoint pair (-1) β

Here `(σ τ)⁻¹ = τ⁻¹ σ⁻¹`. `tensorPoint pair (-1) β` is the point `y ↦ (-1)^⟨β, y⟩` of
`T̂ = Hom(Y, ℂ^×)`, so the cocycle is valued in `T̂` through `ℂ^× ⊗ X → Hom(Y, ℂ^×)`.

## Statement

`ChiCochainCoboundaryStatement.{u, v, w, x}` quantifies over:

- groups `W : Type u` and `Γ : Type v` with a homomorphism `q : W →* Γ` (for LS, the Weil group
  `W_F` mapping to the Galois group);
- abelian groups `X : Type w` and `Y : Type x` with representations `ρX`, `ρY` of `Γ` over `ℤ`
  and a pairing `pair : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ` that `Γ` preserves:
  `pair (ρX σ x) (ρY σ y) = pair x y`;
- a finite set `R ⊆ X`, stable under every `ρX (q w)` and under negation (for LS, the roots of
  `T`);
- `χ : X → W → ℂˣ` with `IsWeilChiDatum q ρX R χ` (Weil-side χ-data on `R`);
- choices `Λ`, `S`, `v₀`, `v₁` with `IsChiChoice q ρX R Λ S v₀ v₁` (the choices of LS (2.5));
- a gauge `p : X → Prop` on `R`: `∀ β ∈ R, p (-β) ↔ ¬ p β`.

Its conclusion is LS Lemma 2.5.A for the cochain `chiCochain` of the module
`Langlands.Endoscopy.TransferFactor.ChiEmbedding`: for all `v w : W`,

    chiCochain … v * dualAct q ρY v (chiCochain … w) * (chiCochain … (v * w))⁻¹ =
      gaugeTwoCocycle ρX pair R p (q v) (q w)

where `chiCochain …` stands for `chiCochain q ρX pair R χ p Λ S v₀ v₁`. In LS notation:
`r_p(v) · σ_v(r_p(w)) · r_p(v w)⁻¹ = t_p(σ_v, σ_w)`.

## Notes

- `chiCochain` with gauge `p` is `s_{p/p₀} · r_{p₀}` (the module `ChiEmbedding` defines it so),
  where `p₀` is the gauge of the choices. LS derive `∂ r_p = t_p` for every gauge from the case
  `p = p₀` and Lemma 2.4.A; this statement includes every gauge.
- Of the χ-data, LS's proof uses only the four fields of `IsWeilChiDatum`: each `χ_α` is
  multiplicative on `W_{+α}`, `χ_{-α} = χ_α⁻¹`, `χ_{σ_w α}(w v w⁻¹) = χ_α(v)`, and
  `χ_α(v²) = -1` when `v` sends `α` to `-α`. It uses no continuity and no property of the
  Artin map.
- The file states the lemma and does not prove it.
