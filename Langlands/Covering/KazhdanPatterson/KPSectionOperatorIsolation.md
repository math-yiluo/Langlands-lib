# Isolating a power class by support

For a pair of compact operator tests, `KPSectionIsolatedPair C F U x` records
invariance of the linear test under rational scalar $n$th roots of unity and two
support conditions. Among $y$ with $y^n$ regular elliptic, either a nonzero
linear value on the orbit of $y$ or a nonzero cover value on the orbit of the
rational lift of $y^n$ requires $y^n$ to be rationally conjugate to $x^n$.

`kpSection_term_eq_of_power` proves that the scalar invariance suffices to make
the linear terms equal above the regular elliptic power class of $x^n$.
Indeed `rootScalarClass_surjective` represents each root class by a scalar
translate of $x$ by a root of unity. Invariance of the weighted term under
rational conjugacy permits this representative. Then `kpTrace_term_central_mul`
translates the test instead of the point, and the test is unchanged.

`KPSectionOperatorExpansion.isolate_of_support` derives the individual orbital
relation at $x$ from a joint expansion, the trace equality, regular ellipticity
of $x^n$ and `KPSectionIsolatedPair`. Away from the specified power class, the
support conditions make the two integrands identically zero. Together with the
linear term identity this gives the hypotheses of
`KPSectionOperatorExpansion.isolate`. This is a consequence of the class and
centralizer calculations in the Library.
