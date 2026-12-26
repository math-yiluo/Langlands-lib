# Detecting the stable singular space on ambient regular rows

`StableCentreRowsStatement` concerns a source Levi $M$ of $X$ over a
nonarchimedean local field of characteristic zero, a germ centre $D$ and
stable class data $S$ for $M$. Let $H$ be the regular filter at its parameter,
$R$ its restriction to ambient regular indices, $r_i$ the stable rows, and
$B$ the stable geometric distributions over the **full** semisimple fibre.
The centre supplies orbit representatives and finiteness of the local test
quotient. The statement gives the ordinary germ property of `D.ordinary`
and finite dimension of $B$.

For `S : StableSource M` the source is quasi-split with geometrically inner
twist, trivial character and coherent measures including compatible Haar
measures on geometrically conjugate neutral tori. `sourceRows` and `stableRow`
give $r_i=\sum_j M.\mathrm{tests}.\mathrm{eval}(j)$ with coefficient one on
each chosen rational orbit representative in the stable class of $i$.
Each evaluation uses `Source.normalized`, with the square-root discriminant
factor and the neutral quotient measure from the source Haar data.

For **any** ordinary germ map $g$ at $H$, and any linear subspace $N$ of
the distribution space,

$$ B \subseteq N \quad\Longleftrightarrow\quad g(r_i)\in N
  \text{ eventually along } R. $$

In particular `RowDiagonalLaw` holds for these stable rows. In each finite
basis of $B$ one can linearly realize coefficient vectors by tests, recover
the coefficients by evaluation and distinguish different vectors on $R$.
For any linear functional $c$ on distributions and any orbital test class $f$,
$r_i(f)=c(g(r_i))$ eventually on $R$ exactly when $\delta(f)=c(\delta)$
for every $\delta\in B$.

This derives the stable diagonal interpolation and independence step used with
Arthur, *A stable trace formula III*, §3, setup on p. 34, (3.5)–(3.6) on p. 35 and (3.7) on p. 36, and the
singular comparison on pp. 37–38. No stable weighted expansion is asserted.
