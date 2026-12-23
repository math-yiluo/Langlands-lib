# The two-place simplifications of the geometric expansions

Arthur, *A stable trace formula III. Proof of the main theorems*, pp. 41–42, uses two simplifications in Corollary 3.3. The ordinary argument follows *The invariant trace formula II. Global theory*, Theorem 7.1(b), especially p. 539. For the stable version the proof starts from *A stable trace formula I. General expansions*, Theorem 10.1(b), (10.4) on p. 131.

## Proper Levi terms

`TraceProducts.cuspidal` is the sum of the two-place spaces for a family of product maps to a common test space. This lets the local test spaces depend on the choice of the place carrying an almost compact factor. The pair of cuspidal places can vary between products.

`TraceProducts.Splits` is an input on a weighted linear form for a proper Levi. For each pair of distinct places it requires a partition separating them, a binary splitting formula on products for that partition, and vanishing in each proper block when the component at the specified place in that block is cuspidal. In the intended application the partition must be one for which splitting holds, and the block vanishing comes from taking a constant term. The coefficient uses `dCoeff` with the volume normalization of `SplittingFactors` multiplied by $n(L,K)^{-1}$. Use $n=1$ in the ordinary formula and the centre index in the stable formula. The proof is independent of the index. Compare Arthur, *On the transfer of distributions: weighted orbital integrals*, (4.6) and (6.1)–(6.3). The regular formulas there illustrate the normalizations. Splitting for all the basis elements in the sums is required separately.

`Splits.vanish` applies `geometricSplit_extremes`. When both blocks use proper ambient Levis the first cuspidal place kills the summand. In the two extreme pairs one factor has the original proper Levi as ambient group. The cuspidal place in its block kills it. The form thus vanishes on each generating product and hence on the sum of the spans.

## Orbital coordinates

Both results below take `GeometricExpansionStatement` and orbital `FormSupport` as inputs for the orbital sums. The expressions use `GeometricTrace` and `GeometricLeviExpansion`, with their Levi Weyl ratios.

* `GeometricTrace.invariant_cuspidal` uses the ordinary expansion with the full-group term separated, as in Part I, Proposition 2.2, (2.9), p. 32. Applying the vanishing lemma to each weighted term leaves the orbital form, evaluated on the full invariant basis with the coefficients $a$.
* `GeometricTrace.residual_cuspidal` assumes the stable expansion (10.4) for a quasi-split group and `StableLocal`, the local comparison at the smaller group in Part III, (1.2). The supplementary distributions vanish by that comparison. The identity datum at each proper Levi, as in (10.5), now contributes zero by the same splitting argument. For the remaining orbital term, `OrbitalLevis.stable_cover` combines support on the extended geometric domain, `OrbitalComparison` from the smaller global comparison (1.4), and compatibility of restriction with stability. A nonzero residual coefficient belongs to the induced stable domain. It belongs to the stable basis either by ellipticity or by the restriction law for the inducing datum. Thus the orbital expansion, cf. Part I, Lemma 7.2(b), pp. 95–96, can be taken over the stable basis alone, with coefficients $b$.

These are conditional deductions for tests in the indicated spans. They require the stated expansions, lower comparisons and splitting inputs on the group to which each deduction is applied.
