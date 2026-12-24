# The product of three gauge signs is a coboundary

Module `Langlands.Endoscopy.TransferFactor.GaugeSignCoboundary`. Its declarations are in the
namespace `Langlands.Endoscopy.TransferFactor.ChiCochainCoboundary`, next to the lemmas of
`Langlands.Endoscopy.TransferFactor.ChiCochainCoboundaryProof` that it uses.

## Source

R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987),
219–271, §2.4, Corollary 2.4.B: for gauges `p, q` on the roots, the cocycles `s_{p/q}` satisfy
`s_{p/q} s_{q/r} = s_{p/r}` up to a coboundary. LS state the relation only up to a coboundary. This
file proves an exact form of it, with the coboundary written out.

## Statement

Here `gaugeSign ρX pair R p₁ p₂ σ` is the gauge sign `s_{p₁/p₂}(σ)` of
`Langlands.Endoscopy.TransferFactor.ChiEmbedding`: the product of `(-1) ⊗ β` over the `β ∈ R`
with `p₁(β) ∧ ¬ p₁(σ⁻¹β) ∧ p₂(β) ∧ p₂(σ⁻¹β)` or `p₁(β) ∧ p₁(σ⁻¹β) ∧ ¬ p₂(β) ∧ p₂(σ⁻¹β)` (the
condition `signCond` of `Langlands.Endoscopy.TransferFactor.ChiCochainCoboundaryProof`). Every
value is a sign, so `s_{p/q} = s_{p/q}⁻¹`. The relation of Corollary 2.4.B therefore says that
`s_{p₁/p₂} s_{p₁/p₃} s_{p₂/p₃}` is a coboundary.

* `gaugeTriple pair R p₁ p₂ p₃ : T̂` is `t = ∏ (-1) ⊗ β` over the `β ∈ R` with `p₁(β)`, `¬ p₂(β)`
  and `p₃(β)`. Here `T̂ = Hom(Y, ℂ^×)` is `Multiplicative Y →* ℂˣ`.
* `gaugeSign_mul_mul`: let `pair : X × Y → ℤ` be invariant under `Γ`, let `R ⊆ X` be a finite set
  stable under the action of `W` (through `q : W →* Γ`) and under negation, and let `p₁, p₂, p₃` be
  gauges on `R` (`p(-β) ↔ ¬ p(β)` for `β ∈ R`). Then for every `w ∈ W`

      s_{p₁/p₂}(σ_w) · s_{p₁/p₃}(σ_w) · s_{p₂/p₃}(σ_w) = t · (w t)⁻¹,   t = gaugeTriple R p₁ p₂ p₃,

  with `w` acting on `T̂` through `dualAct`.

The pointwise identity `s_{p₁/p₂} s_{p₂/p₃} = s_{p₁/p₃}` is false in general. On the root system
`A₂` there are gauges for which it fails, so the coboundary `t (w t)⁻¹` is needed.

## Proof

`parity_identity_three` is a parity identity on twelve truth values: the values of the three
gauges at `β`, at `σ⁻¹β`, at `-β` and at `-σ⁻¹β`, where the values at `-β` and `-σ⁻¹β` are the
negations of those at `β` and `σ⁻¹β`. Consider the six conditions `signCond` for the pairs
`(p₁, p₂)`, `(p₁, p₃)` and `(p₂, p₃)` at `β` and at `-β`. The identity says that the number of these
that hold has the same parity as the number of the points `β`, `σ⁻¹β`, `-β`, `-σ⁻¹β` at which
`p₁ ∧ ¬ p₂ ∧ p₃` holds. Lean checks it by a case split on the six free truth values.

`gaugeSign_mul_mul` writes both sides as products `sgnProd pair R e = ∏ ((-1) ⊗ β)^{e(β)}`. On the
left it uses `gaugeSign_eq_sgnProd`, `sgnProd_mul` and `sgnProd_inv`. On the right it uses
`prod_filter_eq_sgnProd` and `dualAct_sgnProd`, which carries `w` across the product as a
reindexing by `σ_w⁻¹`. Then `sgnProd_eq_of_parity` (for the gauge `p₁`) reduces the equality of the
two products to the equality of the exponents modulo 2 at `β` and `-β` together. That is
`parity_identity_three`. These lemmas are all in
`Langlands.Endoscopy.TransferFactor.ChiCochainCoboundaryProof`.
