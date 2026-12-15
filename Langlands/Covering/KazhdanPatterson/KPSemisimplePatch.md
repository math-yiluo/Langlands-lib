# Patching tests near semisimple elements

A `KPOrbitCondition` on a point and a Schwartz–Bruhat test is invariant under
conjugating the point and depends on the test only through the values on the
point's orbit. Let $R$ be a nonzero finite-dimensional semisimple algebra
over a characteristic-zero nonarchimedean local field. For a `KPPowerDomain`
in $R$, suppose every element of the domain with semisimple left multiplication
has a neighborhood on which one test satisfies the condition.
`KPOrbitCondition.patch` gives a single test supported in the domain satisfying
the condition everywhere on it.

The orbit closure argument `kpSemisimpleInClosure` uses the polynomial selector
`semisimplePolynomialSelector` to write $x=s+N$ with $s$ semisimple and $N$
nilpotent in the centralizer of $s$. For every nonzero $t$, the element
$t^{-1}N$ satisfies a monic power of $X$. By
`ConjugationDomain.exists_isCompact_conj_of_integral` one compact subset of
the centralizer contains a conjugate of each such element. Consequently every
neighborhood of $s$ contains a conjugate of $x$, since the translates by $s$
of the scaled compact sets lie in that neighborhood for all small $t$.

Closedness and invariance keep $s$ in the domain. The theorem
`exists_clopen_neighborhood_conjugate_into_slice` provides an invariant clopen
neighborhood of $s$ where every point has a conjugate in the neighborhood of
validity of the local test. This clopen set also contains $x$. Finitely many
such sets cover the compact representatives, hence the domain. At each step
a clopen cutoff replaces the preceding test on an entire invariant set, so
every orbit sees a single test. A final cutoff imposes the support condition.
