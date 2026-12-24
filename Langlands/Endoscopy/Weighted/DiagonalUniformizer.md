# Expansion and the place filtration

At a branch \(o\) above parameter zero, `baseSeries` restricts the expansion
of `DiagonalBranch` to the deck invariant ring. Both expansion maps are
injective. For a function \(a\) on either the cover or the quotient,
\[
 X^m\mid \operatorname{series}_o(a)
 \quad\Longleftrightarrow\quad a\in\mathfrak p^m
\]
where \(\mathfrak p\) is respectively `o.place` or `o.basePlace`.
In particular `fixedParameter` belongs to the base place but lies outside
its square. It is a uniformizer after localization.

The proofs use the following observation for a Dedekind domain \(A\) and a
map \(f:A\to L[[X]]\) to power series over a field. Suppose the preimage
of \((X)\) is a maximal ideal \(\mathfrak p\), and \(f(t)=X\).
Then \(\ker f\) is a prime strictly contained in \(\mathfrak p\), since
it omits \(t\). Every nonzero prime is maximal, so this kernel vanishes.
Also \(f^{-1}((X^m))\) contains \(\mathfrak p^m\), so it divides
\(\mathfrak p^m\) as an ideal. It therefore equals \(\mathfrak p^i\) for
some \(i\le m\). Applying the containment to \(t^i\) gives \(X^m\mid X^i\),
and the coefficient of degree \(i\) forces \(i=m\).

The required preimages follow from the constant coefficient formula and
the definitions of the two places. The deck action fixes the parameter,
so the same expansion \(X\) supplies \(t\) on both charts and their
quotients. These give `series_dvd_iff` and `baseSeries_dvd_iff`.
