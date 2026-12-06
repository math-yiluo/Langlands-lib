# Reduction of the tempered holomorphy statement

`temperedHolomorphyReduction` proves `TemperedHolomorphyReductionStatement`
from `HolomorphyReduction`. It deduces the holomorphy and nonvanishing of
Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §I.1 (2), given the
adjacent unitary case, the strict tempered case, the normalized cocycle,
and existence of unnormalized presentations and pair factors.

For holomorphy, apply `normalized_holomorphic_of_adjacent` to tempered blocks
and nonnegative real gaps. A zero gap uses adjacent unitary holomorphy
because `glTemperedUnitarity` makes each irreducible tempered block
unitarizable. A positive gap uses strict tempered holomorphy because an
adjacent transposition has only one inversion.

For nonvanishing, let \(\rho\) send each original index to its rank after
sorting lexicographically by \((\operatorname{Re}s_i,i)\). An inversion
\((i,j)\) of \(\rho\) must have \(\operatorname{Re}s_i>\operatorname{Re}s_j\)
because equal real parts preserve index order. Put \(v=\rho\sigma^{-1}\).
For any inversion \((a,b)\) of \(v\), the rank of \(\sigma^{-1}b\) lies
before the rank of \(\sigma^{-1}a\) in the sorted list, so
\(\operatorname{Re}((\sigma s)_a-(\sigma s)_b)\geq 0\).
The holomorphy argument therefore gives a regular presentation for \(v\)
at \(\sigma s\).

Given a normalized value \(P\) of \(\sigma\) at \(s\), the presentation
composition lemma constructs a regular value of \(v\sigma=\rho\) equal
to \(Q\circ P\), where \(Q\) is the value of the presentation for \(v\).
The strict tempered hypothesis makes \(Q\circ P\) nonzero. Since composition
with the zero map gives zero, \(P\) is nonzero.
