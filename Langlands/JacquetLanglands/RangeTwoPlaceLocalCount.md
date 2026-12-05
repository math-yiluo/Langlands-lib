# Counting with a two-place identity: a supercuspidal pair at the first place

The module `Langlands.JacquetLanglands.RangeTwoPlaceLocalCount` proves `rangeTwoPlaceLocalCount`.

## Statement

Let `F₁`, `F₂` be nonarchimedean local fields of characteristic zero, `D₁`, `D₂` central division
algebras over them of dimension `(r + 1)²`, and Haar measures on `GL_{r+1}(F_j)` and `D_jˣ`.
Let `σ₁ k`, `σ₂ k` (`k` in a finite type) be irreducible admissible representations of `D₁ˣ`,
`D₂ˣ`, and `π₁ l`, `π₂ l` (`l` in a type with at most one element) irreducible admissible
representations of `GL_{r+1}(F₁)`, `GL_{r+1}(F₂)`, with `π₂ l` generic with unitary central
character. Suppose that for all matching pairs `(f₁, f₁')` with `f₁` of vanishing constant terms
and all matching pairs `(f₂, f₂')` of an elliptic and a regular test,

`∑ k, tr σ₁ k (f₁') tr σ₂ k (f₂') = ∑ l, tr π₁ l (f₁) tr π₂ l (f₂)`.

Let `ρ` be a square-integrable supercuspidal representation of `GL_{r+1}(F₁)` with
Jacquet–Langlands partner `τ ≃ σ₁ k₀`. Assuming
`SupercuspidalCoefficientDivisionMatchingTraceStatement` and `JacquetLanglandsCharZeroStatement`:
`k₀` is the only `k` with `σ₁ k ≃ τ`; and some `l` has `π₁ l ≃ ρ`, `π₂ l` square-integrable,
with a Jacquet–Langlands partner equivalent to `σ₂ k₀`.

## Proof

`exists_supercuspidalMatchingTraceSelection` applied to the families `σ₁` and `π₁` gives a
matching pair `(f₁, f₁')` with `t = tr τ(f₁') ≠ 0`, `tr σ₁ k (f₁') = t` or `0` according as
`σ₁ k ≃ τ` or not, and `tr π₁ l (f₁) = (-1)^r t` or `0` according as `π₁ l ≃ ρ` or not
(`Character.distribution_eq_of_equiv` on equivalent members). Dividing the identity by `t`
gives, on the subfamilies `{k | σ₁ k ≃ τ}` and `{l | π₁ l ≃ ρ}`, the hypothesis of
`exists_jacquetLanglandsPartner_of_matching_trace_sum` at `F₂`, which concludes.

## Source

Deligne–Kazhdan–Vignéras (1984), Section B.1.b–f, printed pp. 78–81.
