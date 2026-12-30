# Proof of the split \(SL_2\) trace step

`ordinarySL2` proves `OrdinarySL2Statement` by specializing the proper
Levi expansions of James Arthur, *A stable trace formula I. General
expansions*, §10, Theorem 10.1, pp. 131–136. The presentation
`SL2Diagonal` supplies the unique proper Levi, its diagonal embedding
and its Weyl action. The proof determines which terms can survive in
the smaller expansions in (10.6).

We use the coefficient \(\lvert W_0^M\rvert/\lvert W_0^G\rvert\)
in (10.3), as in (10.4). The display of (10.3) on p. 131 prints the
product of the two orders. The proof of Theorem 10.1 uses the inverse
ambient order in passing from (10.9) to the final sum on pp. 135–136.

## The dimension bound

For a component \(C\), the group \(C_{\rm der}\) is semisimple by
the simply connected cover data. Suppose its Lie dimension is less
than three. Base change to the algebraic closure preserves both
semisimplicity and dimension. By `lowDimensionSolvable` the resulting
group is solvable. Apply `IsSemisimple.hasTrivialSolvableRadical` to
the identity inclusion of this smooth connected group. Its range is
trivial, so every geometric point of the derived group is the identity.

Every commutator of geometric points of \(C\) lifts to that derived
group. Indeed, `SubgroupFunctor.ContainsCommutators.baseChange` preserves
the commutator condition and `SubgroupFunctor.range_baseChangeHom`
identifies the resulting subgroup with the range of the base-changed
inclusion. The lift is the identity, hence the commutator is too.
The geometric points of \(C\) therefore form a solvable group.
Since \(C\) is connected reductive, `IsConnectedReductive.isTorus_of_isSolvableGroupScheme`
shows that it is a torus. This proves `isTorus_of_lt_three`.

The derived inclusion has injective tangent map. The ambient Lie
algebra has dimension three by `SpecialLinear.lieDimension_fin_two`
and the chosen isomorphism, so `sl2_bound` bounds the derived dimension
by three. The split pinning gives quasi-splitness via
`Elliptic.SL2.isQuasiSplit_group`. This rules out the equal-dimension
case of `GlobalKGroup.Smaller` for every immediate auxiliary group.
Each component of such a group has derived dimension strictly below
three, so it is a torus. Choose one component and apply
`OrbitalLevis.isEmpty_of_torus`. A proper Levi would have derived
dimension strictly below that of the torus, which is zero.

The diagonal Levi itself has strictly smaller derived dimension than
the ambient group, so the same argument proves that its chosen
component is a torus. By `CoefficientCase.noProper_of_torus` it has no
proper endoscopic data. Indeed, this torus gives quasi-splitness,
so any proper datum would again require a derived dimension below zero.

## The two trace differences

With the ordinary inputs, stability of the smaller full residuals and
`TraceInputs`, `ordinaryLeviExpansion` constructs the unique trace step
\(T\) with `TraceExpansions`. Fix a test \(f\) and choose the matched
tests \(g_e\) supplied by `AuxiliaryRows`. The matched-test equation
for (10.6) expresses `T.difference f` as the weighted sum of the
smaller residual differences at \(g_e\). By `AuxiliaryRows.expansion`
each such difference is a stable sum over an empty Levi list. Thus
`zero_difference` gives `T.difference f = 0`. Since the ambient group
is quasi-split, its endoscopic and residual differences agree.

Use `SL2Diagonal.withFacts` to supply `sl2LeviExpansion` with the
quasi-splitness and empty proper datum list just proved. The rational
Weyl group of the ambient group has order two and that of the
diagonal torus has order one, giving the ratio \(1/2\). Write
\(o(f),t(f),s(f)\) for the orbital, transferred and stable expressions
of `SL2LeviData`. The specialization gives \(o(f)=t(f)\) and

\[
 I^{\mathcal E}(f)-I^{\mathcal E}_{\rm orb}(f)=\tfrac12 o(f),
 \qquad
 S^G(f)-S^G_{\rm orb}(f)=\tfrac12 s(f).
\]

Cancelling the common nonzero factor \(1/2\) gives \(t(f)=s(f)\),
so both differences equal \(\tfrac12 s(f)\). The same specialization
gives one label on each side of the marked identity pair and group,
Levi and extension coefficients equal to one. Its left sum equals the
residual difference and subtracting that difference from the right
sum gives zero. These identities do not require `StableLocal`.
For uniqueness, forget the additional identities and apply uniqueness
in `ordinaryLeviExpansion`.
