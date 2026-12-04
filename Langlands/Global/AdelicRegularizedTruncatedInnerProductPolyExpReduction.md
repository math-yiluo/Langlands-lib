# Lapid's regularized integrals are polynomial exponential in `T`: reduction

Source: E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
in *On Certain L-Functions*, Clay Math. Proc. 13 (2011), printed pages: §5.2, the integrals
`I_P(φ, ψ, χ_C, T, ω)` (p. 320); Lemma 5 (2) and formula (11), from which Lapid derives it
(p. 321). The computation is that of §5.1 (pp. 318–319) for two forms.

## Result

`Langlands.Global.regularizedTruncatedInnerProductPolyExp_of_relative` proves

```
RelativeTruncatedInnerProductPolyExpStatement →
  RelativeTruncationRapidDecayStatement →
    RegularizedTruncatedInnerProductPolyExpStatement
```

The conclusion is Lemma 5 (2): for a standard parabolic subgroup `P` and automorphic forms
`φ, ψ ∈ 𝒜_P` with given exponent expansions of their constant terms, the regularized integral
`I_P(φ, ψ, τ̂_P, T, ω₀)` exists for every sufficiently positive `T` and every `ω₀` outside finitely
many affine hyperplanes with nonzero directions, and as a function of `T` it is polynomial
exponential, with exponents among the linear forms

```
T ↦ ω₀(T_Q − T_G) + ⟨λ_{S,j} + conj λ'_{S,j'} − 2ρ_S, (T^G)_S⟩,    P_S ⊆ Q ⊆ P standard,
```

(`ω₀ ∘ (levelProjection Q − levelProjection G) + truncatedInnerProductExponent S (lam S j)
(lam' S j')` in the statement), and with a number of terms counted with their degrees
(`IsPolyExpWithin`) bounded by a constant `l` which depends only on the bound `b` for the numbers
of exponents and the bound `n` for the orders of the polynomial orbits.

The first premise is Lapid's formula (11) for the relative truncations `Λ^{T,Q}` on the Levi
quotient at each fixed right translate. The `Q`-term proof integrates these pairings over the
compact variable. The second premise gives the rapid decay of `Λ^{T,Q} φ`.

## Proof

The proof assembles the closed form of the `Q`-terms proved in
`Langlands.Global.AdelicTwistedPairingQTerm`.

1. *Thresholds.* The rapid decay premise gives, through
   `relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay`, a threshold `c₂` beyond which
   the decay hypothesis `ArthurTruncation.RelativeDecayAt` holds for every standard `Q`. Formula
   (11) gives a threshold `c₁` and, for each `(b, n)`, a bound `l₁` such that
   `ArthurTruncation.LeviElevenAt` holds for every standard `Q`. Formula (11) is instantiated with
   the Haar measure `Measure.haar` on the norm-one group `M_Q(𝔸)¹`, and the Levi pairing in
   `LeviElevenAt` integrates over `M_Q(F) \ M_Q(𝔸)¹` for the induced quotient measure
   (`LeftCosetSpace.discreteQuotientMeasure` of the discrete subgroup `M_Q(F)`). The threshold of
   the statement is `c₀ = max c₁ c₂`.

2. *Hyperplanes.* The finite set of exceptional hyperplanes for `(P, k, k', λ, λ')` is the union
   over `Q ⊆ P` of `ArthurTruncation.qHyperplanes`; their directions are nonzero by
   `qHyperplanes_fst_ne_zero`. A parameter `ω₀` avoiding all of them lies in every regular set
   `qRegularSet` (`mem_qRegularSet_of_forall_ne`).

3. *The bound `l`.* For each pair `(Q, P)` of sets of simple roots, the cone of
   `τ_Q^P τ̂_P` is a translated simplicial cone; `exists_isTranslatedConeData` provides its
   closed-form data (a finite index type, nodes, and polynomial coefficients for degree `2n`).
   The number of terms of the `Q`-term is bounded by an explicit expression `l_{Q,P}` in `b`, `n`,
   `l₁`, the number of standard parabolic subgroups and the size of the index type. The constant
   of the statement is

   ```
   l = ∑_{P'} #{Q ⊆ P'} · ∑_{Q'} l_{Q',P'} ,
   ```

   both sums over all sets of simple roots.

4. *The `Q`-terms.* For `Q ⊆ P`, `exists_qTerm_of_automorphicOn` gives a function `M_Q(ω, T)`
   which is meromorphic in coordinates in `ω` on `qRegularSet`, equals the `Q`-term

   ```
   ∫_{Q(F)\G(𝔸)¹} Λ^{T,Q} φ(g) conj(Λ^{T,Q} ψ(g)) e^{⟨ω, H_Q(g)⟩} τ_Q^P(H_0(g) − T) τ̂_P(H_0(g) − T) dg
   ```

   (the integral of `twistedPairingIntegrand` for the quotient measure of `μ₁`)

   whenever `T` is beyond `c₀` and `ω` lies in a cone `negativeCorootParameters C_Q` (where the
   integral converges absolutely), and whose value at `ω₀` is polynomial exponential in `T` with
   exponents in the set `A` of the statement and at most `l_{Q,P}` terms.

5. *Continuation.* Fix `T` beyond `c₀`. The sum `∑_{Q ⊆ P} M_Q(ω, T)` is meromorphic in
   coordinates on the intersection of the regular sets, which is open and dense in coordinates
   (`IsOpenDenseInCoordinates.iInter`, `isMeromorphicInCoordinatesOn_sum'`). On the cone
   `negativeCorootParameters (∑_Q C_Q)`, which is open in coordinates and nonempty, every
   `Q`-term converges and the sum equals `twistedTruncatedInnerProduct`. This is the definition of
   `HasRegularizedTruncatedInnerProduct` with value `∑_Q M_Q(ω₀, T)`, and
   `regularizedTruncatedInnerProduct_eq` identifies this value with
   `regularizedTruncatedInnerProduct`.

6. *Polynomial exponential form.* `T ↦ ∑_Q M_Q(ω₀, T)` is a finite sum of polynomial exponential
   functions with exponents in `A`; `IsPolyExpWithin.finset_sum` bounds its number of terms by
   `#{Q ⊆ P} · ∑_{Q'} l_{Q',P} ≤ l`.

The sums over `Q ⊆ P` are taken over the subtype of `SP.powerset`, and `Finset.sum_coe_sort`
converts them to the sum in the definition of `twistedTruncatedInnerProduct`.
