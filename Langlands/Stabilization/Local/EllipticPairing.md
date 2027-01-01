# Removing the exceptional restriction on elliptic representatives

`EllipticPairing.Statement` isolates the last two applications of local
interpolation in Mœglin–Waldspurger II, X.3.5, pp. 1165–1166, formulas
(1)–(4). It is a conditional implication on the nonarchimedean regular
locus.

For a Levi \(L\), `Piece` uses a subset of ambient strongly regular
points of the Levi as elliptic representatives. At each of them a
centralizer model with compact quotient by the split component witnesses
ellipticity. The measure on this subset is a parameter. In the application
it is the class measure with \(i'(\gamma)\) from p. 1149 included, as in
the notation of p. 1166. In particular the statement does not construct
a class measure or assert that a chosen set of representatives is exhaustive.

Write \(c_L(f)\) for the ordinary orbital evaluation of the normalized
constant term, and \(b_L(f)\) for the invariant weighted value minus the
endoscopic weighted value on the same orbit. These use the two integrals
of `Weighted.ComparisonInputs`. We group Levis up to conjugacy, with the
normalizer quotient and split ranks of X.2, pp. 1148–1149. The identity
`Family.vanishes` is the vanishing of

\[
 \sum_L\frac{(-1)^{a_{L,G}}}{|W(\widetilde L)|}
 \left(\int\overline{c_L(f)}\,b_L(g)
       +\int\overline{b_L(f)}\,c_L(g)\right).
\]

These are the two terms of the geometric reduction in X.3.2, p. 1154,
with conjugation in the first variable. For \(g\) relatively cuspidal,
the terms away from the distinguished Levi reduce to (1) on p. 1166
by the strict enlargement hypothesis. The two terms there at the
distinguished Levi are (3) and (2), respectively.

`relative` means that constant terms vanish for the **listed** Levis
which do not contain a conjugate of the distinguished Levi, with
containment tested on the embedded twisted rational points. `cusp` tests
vanishing for the listed proper Levis. Distinctness up to mutual
containment does not ensure completeness. To interpret these predicates
as the geometric cuspidality conditions one needs representatives of
all the required Levi classes and compatibility of the constant terms
under conjugacy.

The allowed space is `Twisted.tests t q`. Its regular orbital evaluations
must vanish near the exceptional labels for the specified map \(q\)
with its given target topology. The labels form the image of
`Twisted.thetaF` for a special triplet and the empty set otherwise.
The statement quantifies over arbitrary \(q\). Identifying the allowed
space with the geometric restriction of VIII.4.4, pp. 974–975, requires
appropriate semisimple class coordinates and their neighborhood
structure. An arbitrary map need not separate even the exceptional
semisimple classes.

`small` additionally requires a relatively cuspidal test to be the sum
of an allowed test and a `cusp` test. When the above identifications
hold, this includes the Paley–Wiener decomposition used on p. 1165 when
its nonelliptic part satisfies the restriction. The decomposition is
existential and no Paley–Wiener projection is chosen. The input
`extension` takes the implication needed from the corollary and symmetry
remark of X.3.4, pp. 1162–1163, after passing to the geometric expression.
For general choices of family and labels it is an explicit assumption.
The hypothesis `probes` requires
local interpolation by allowed tests. Near a point with nonzero orbital
functional one can isolate a set of positive finite measure by the
ordinary orbital values on one Levi, with zero values on the other
pieces. For the distinguished Levi the isolating test must also be
relatively cuspidal.

Under these hypotheses, local constancy of the differences, agreement
on strict enlargements and agreement on the distinguished Levi for
cuspidal and allowed tests, the statement gives the pairing identity
with arbitrary first test and relatively cuspidal second test. It gives
pointwise agreement on all pieces for a relatively cuspidal test and
on the distinguished piece for **every** test. Passage from elliptic
representatives to all regular classes by descent is separate.
