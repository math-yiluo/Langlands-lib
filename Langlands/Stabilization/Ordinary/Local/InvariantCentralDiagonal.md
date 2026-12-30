# The ordinary diagonal on locally cuspidal tests

`InvariantCentralDiagonalStatement` gives the passage from (3.3)
to (3.4) in the central case of Arthur, *A stable trace formula
III*, §3, pp. 30–31, with the singular comparison on p. 33.
At a central translate of the unipotent fibre the restriction on
the ambient test follows from $\mathcal H^0$ on pp. 27–28 when
the parabolic labels span the induced part, by
`ParabolicGermTestsStatement`. The lemma only uses the restriction
at the one ambient germ centre in question. The noncentral
descent argument on p. 31 is separate.

## Inputs

Let $M$ be a proper Levi of $X$ over a nonarchimedean local field
of characteristic zero. Use the comparison inputs $C$ including
weighted descent, germ centres $D,U$ on $M,X$ respectively and
the hypotheses of `EllipticUnipotentGermComparisonStatement`.
These include coherent measures, row laws, proper Levi covers
with a finite ambient cover, induced comparison rows on the
cover of $M$, and local induction for comparison and germ pairs.
Assume the regular comparison on cuspidal tests at points
elliptic in $M$ and regular in $X$, as in Arthur, *On the transfer
of distributions. Weighted orbital integrals*, Proposition 10.3(a),
pp. 102–104. Assume the equisingular expansion of the two
integrals and generation of the fibre distributions at $D$ by
`cuspidalComparisonGenerators`, which supply central deformations.
Finally take the paired germ expansions with common Levi indexing
and top germs $g^{\mathcal E},g$.

## Diagonal and comparison

Write $E=I_M^{\mathcal E}-I_M$ and $p=D.\mathrm{ordinary}$. Let
$N$ consist of quotient tests which agree as regular germs at
$U$ with an elliptic test. For every $f\in N$, eventually on
equisingular inputs approaching $D$,
\[
 g^{\mathcal E}(\delta)(f)=g(\delta)(f),\qquad
 E(\delta)(f)=E(p\delta)(f).
\]

Take an invariant clopen cut isolating the Jordan fibres over
$O$ in the stable fibre of $D$. Put $W=\mathrm{sourceOver}(M,O)$
and let $r_i$ be the ordinary regular evaluations. The space $W$
is finite dimensional. A linear map $\varepsilon$ to Levi tests
represents $E(-)(f)$ on $W$ for every $f$. For $f\in N$ it also
represents $E(-)(f)$ on nearby ambient-regular rows in the cut.
For such $f$ and any finite basis $b$ of $W$, eventually there
\[
 E(r_i)(f)=\sum_j [p(r_i)]_{b,j}\,E(b_j)(f).
\]
Agreement of any Levi quotient test with $E(-)(f)$ on these
nearby rows is equivalent to agreement on all of $W$. In
particular, vanishing on those rows is equivalent to vanishing
on $W$. Neighbourhoods may depend on the tests.
