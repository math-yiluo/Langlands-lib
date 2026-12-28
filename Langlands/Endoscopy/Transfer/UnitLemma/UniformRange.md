# Simultaneous residue characteristic bounds for descent

Waldspurger, *L'endoscopie tordue n'est pas si tordue*, §§4.3–4.4, p. 48,
uses $p>N(G)e_F+1$ for the exponential, with $N(G)$ the maximum of the
dimension and the largest positive $m$ satisfying
$\varphi(m)\leq\operatorname{rank}(G)$. Sections 4.9–4.11, p. 52, require
both Lie identities for the groups arising from semisimple descent.
`UniformRangeStatement` combines the two characteristic-zero Lie statements
as hypotheses. It uses fields and groups in `Type` as in those statements.

For a bound $d$ on Lie dimensions and a finite set of rational scales, a
single cutoff $N$ suffices for the following conclusions at $p>N$.

* The residue characteristic is odd and every nonzero scale in the set is
  a $p$-unit. One can include both root and coroot scales.
* `OrdinaryUnits F d` supplies the conclusion of
  `LieTrace.OrdinaryUnitStatement` whenever the source has Lie dimension at
  most $d$. It keeps the pinned duality, ordinary geometry, trivial twist and
  cocycle, the factor value one on integral pairs of unit source discriminant,
  the common additive character, the two ambient masses one, and transport
  via the Cartan exponentials. `OrdinaryMatches` uses the normalized sums
  with the specified factor on the source.
* `NonstandardUnits F d` supplies the conclusion of
  `Nonstandard.NonstandardUnitStatement` when both Lie dimensions are at
  most $d$ and the positive scales are $p$-units. The stable sums in
  `LeviTriple.Matches` use corresponding centralizer measures and no
  discriminant. They include existence of matched families and convergence.
  Both assertions use the two hyperspecial lattice indicators.

If in addition $p>d(d+1)!e_F+1$, then `WaldspurgerGroupBound F G` holds
for every affine group locally of finite type of Lie dimension at most $d$.
Indeed, $\varphi(m)\leq d$ for $m>0$ forces every prime divisor of $m$ to
be at most $d+1$, and the product formula for the totient gives
$m\leq d(d+1)!$. This sufficient estimate is deliberately coarse.
For $e_F\leq E$ one may take the fixed cutoff
$\max(N,d(d+1)!E+1)$. Without an upper bound on ramification the second
inequality retains $e_F$. For finitely many groups one can take $d$ to be
the maximum of their Lie dimensions. Identifying the groups and their
scales in a given descent is a separate geometric question.
