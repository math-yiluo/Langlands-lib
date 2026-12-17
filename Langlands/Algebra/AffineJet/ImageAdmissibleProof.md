# Images of admissible sets of arcs under polynomial maps

`Langlands.AffineJet.imageAdmissible` proves
[`ImageAdmissibleStatement`](PolynomialLifting.md) over any field $k$ and
for any finite coordinate type $J$ with decidable equality. Let $f$ be a
polynomial map on $k[[X]]^J$ and let $Z$ be an $M$-admissible set of arcs.
If the Jacobian determinant has order at most $e$ everywhere on $Z$, then
$f(Z)$ is $N$-admissible for every $N$ with $2e<N$ and $M+e\le N$.

This is Proposition 10.4.1 in Goresky, Kottwitz and MacPherson,
*Codimensions of root valuation strata*, arXiv math/0601197v1, §10.4,
p. 22 (source `gkm-root-valuation-strata-math-0601197v1`). The proof uses
the inclusion in Lemma 10.3.1, §10.3, p. 21.

## Proof

Every set lies in the inverse image of its truncation. For the reverse
inclusion, let $y$ have the same $N$-jet as $f(z)$ for some $z\in Z$.
By `ENat.le_natCast_iff` the order at $z$ is a natural number $d\le e$.
Set $r=N-e$. Then $d\le e<r$ and $r+d\le N$. By `truncate_eq_iff`,
each coordinate of $y-f(z)$ is divisible by $X^N$, hence by $X^{r+d}$.
The second conclusion of `polynomialLifting` at level $r$ now gives an
arc $x$ with $f(x)=y$ and $x\equiv z\pmod{X^r}$.

Since $M\le r$, `Admissible.mono` gives $r$-admissibility of $Z$, including
when $M=0$. Applying `truncate_eq_iff` again shows that $x$ and $z$ have
the same $r$-jet. Thus $x\in Z$, so $y\in f(Z)$ as required.
