# Pairing values and auxiliary choices at infinity

These are reductions for Langlands–Shelstad (1987), Theorem 3.7.A, following
the comparisons for Weil transfer data in `WeilRelativeIndependence`.
The cohomological calculations use archimedean torus duality as a hypothesis.

Uniqueness of the invariant class under the centralizer condition and
uniqueness of sign evaluation identify $\Delta_{III_1}$. Comparison of
splitting classes gives the corresponding result for $\Delta_I$.
Strong regularity gives the ambient centralizer condition. For the change
of $a$-data, `ADataChange.arch_value` supplies the multiplier of $\Delta_I$,
which cancels that of $\Delta_{II}$. For the change of $\chi$-data the
proof forms the quotient characters on the two root systems. The torus
correspondence evaluates their orbit cocycles, so the change in
$\Delta_{III_2}$ cancels that in $\Delta_{II}$. When an argument of a root outside $H$ vanishes,
the proof instead uses `deltaII_eq_zero` for both choices.

The transport reduction uses centralizer bounds on both sides to obtain
isomorphisms and then compares the chosen values with transported witnesses.
`deltaZeroIndependenceReduction` constructs intermediate admissible choices
and chains transport, $a$-data, $\chi$-data and splitting comparisons in
that order.
