# Stable regular rows near a germ centre

`StableRegularEquisingularStatement` concerns a source Levi $M$ in $X$ over a
nonarchimedean local field of characteristic zero, a germ centre $D$ for $M$
and stable class data $S$. Write $p$ for the class parameter, $c$ for the
centre, $K$ for the filter on regular indices induced by neighbourhoods of
$c$, and $r_i$ for the stable row of orbital evaluations at $i$.

For `S : StableSource M` the source is quasi-split with geometrically inner
twist, trivial character and coherent measures including compatible Haar
measures on geometrically conjugate neutral tori. `sourceRows` and `stableRow`
give $r_i=\sum_j M.\mathrm{tests}.\mathrm{eval}(j)$ with coefficient one on
each chosen rational orbit representative in the stable class of $i$.
Each evaluation uses `Source.normalized`, with the square-root discriminant
factor and the neutral quotient measure from the source Haar data.

* All indices in the support of the class sum at $i$ have parameter $p(i)$.
  If $i$ is ambient regular then each such index is ambient regular too.
* `StableCutoffs` holds at $\{c\}$. Neighbourhoods can be shrunk so that
  membership is constant along each row and cutting tests down to that
  neighbourhood preserves the prescribed evaluations inside and kills them
  outside.
* On ambient regular indices $r_i$ lies in the intersection of `regularGeom L`
  with the stable dual. Along $K$ restricted to those indices the rows tend to
  `D.near (stableEquisingularSupport L S)`.
* For any ordinary germ map $g$ at $K$ and any fixed test $f$ in the orbital
  quotient, $g(r_i)(f)=r_i(f)$ eventually along $K$.

This is an auxiliary restriction result for the stable expansions in Arthur,
*A stable trace formula III*, §3, setup on p. 34, (3.5)–(3.6) on p. 35 and (3.7) on p. 36. It separates the
geometry of stable class sums from the existence of weighted expansions.
The final testwise equality does not assert simultaneous equality for all tests.
