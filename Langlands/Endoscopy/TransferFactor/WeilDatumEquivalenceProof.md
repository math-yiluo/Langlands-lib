# Invariance under equivalence of the dual data

`Weil.deltaZeroEquivalence` proves
[`Weil.DeltaZeroEquivalenceStatement`](WeilDatumEquivalence.md) for the
quasi-split product `deltaZero` over a nonarchimedean local field. Fix
`(γH, γG)` with `γG` strongly regular. If `x` carries `D` to `D'`, then
conjugating `jH`, `s₀` and `sH` by `x` preserves the product for any
admissible choices on the two sides. This includes self-equivalences.
An induced automorphism acting on the rational points of `H` lies outside
the statement.

The comparison specializes the last remark of Langlands–Shelstad,
*On the definition of transfer factors* (1987), §4.4, p. 34, to the
product of §3.7, pp. 28–29. It uses
[`EndoscopicDatum.IsEquivalence`](../Data/Basic.md), which requires
`x s x⁻¹ = z s'` with `z ∈ Z(Ĝ)`. The more general condition of §1.2,
pp. 5–6, allows a multiplier in `Z(Ĝ) Z(ξ')⁰`, where `Z(ξ')` centralizes
the image of the second L-embedding. The proof uses centrality in `Ĝ`.

## Pulling back the second choice

Only `D` is assumed to satisfy `Weil.IsQuasiSplitTransferData`.
`EquivalenceTransport.pull` therefore starts from the second choice `c'`
and constructs a choice `b` for `D`. It pulls the dual torus embedding
and both families of root maps back by inverse conjugation by `x`.
Conjugation transports dual splittings,
simple Tits representatives, their products along reduced words, and hence
both χ-embeddings. Applying inverse conjugation to
`fH(w) = j'(u(w)) fG(w)` leaves the same torus cocycle `u`. This gives
a witness for Δ_III₂ with the original value.

The centralizer condition for the dual torus embedding `j'` gives `t`
with `j'(t) = z`. Using `t * c'.sT` for the endoscopic element of `b`
then gives `s` under the pulled-back embedding. To see that `t` evaluates
to one on every coroot, let `r` be such an evaluation. Centrality gives
`f(r a) = f(a)` for the corresponding nontrivial root homomorphism `f`.
If `r ≠ 1`, choosing `a = d / (r - 1)` gives `f(d) = 1` for every complex
`d`, a contradiction. By `scRootPullback`, triviality holds
after pullback on each coroot of the simply connected cover. The spanning
theorem `splitSimplyConnectedCorootSpan` and induction on the integral
span give `scRestriction F K a t = 1`.

## Comparing the products

Thus the restricted endoscopic element is unchanged, and the witnesses
for Δ_I and Δ_III₁ carry over. Once `b` is admissible, `deltaIChoiceValueEq`,
`deltaIIIOneValueEq` with `choiceCentralizerLeTorus`, and the Δ_III₂
uniqueness part of `deltaIIITwoFromCoherence` identify all three witness
values with the chosen values for `D`. The inputs to Δ_II and Δ_IV agree
by construction. `EquivalenceTransport.pull_choice`
records the equality of the restrictions and the equality of both products,
`deltaQuasiSplitPart` and `deltaZero`, for the transported choice. Finally
[`Weil.deltaZeroIndependence`](WeilRelativeIndependence.md)
compares the first choice with `b` for `D`,
giving the asserted equality of products.
