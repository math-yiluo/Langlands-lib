# Central projection of the raw invariant on unipotent labels

`UnipotentRawProjectionStatement` gives a criterion for the specialization
of `Descent.RawInvariant.Projection` to the unipotent range. It is derived
from the two stabilizer calculations in `UnipotentCentralProjectionStatement`,
the description of classes in `UnipotentClassStatement` and the outside
condition in `UnipotentIntegralProjectionStatement`. The formulas being
specialized are (2.4) and (2.6) of J. Arthur, *A stable trace formula I.
General expansions*, §2, pp. 27–30.

Take $S$ containing all infinite places, with levels hyperspecial outside
$S$ and containing the integral levels almost everywhere on each component.
Assume that at each finite place outside $S$ the set of tagged local
unipotent conjugacy classes represented by rational points is finite. Fix a
central extension, a character of its kernel, a distribution basis $D$,
a raw invariant $a$ and a coefficient family $C$.

For any unipotent index $e$, the projection holds if and only if all three
conditions below hold.

* If $e$ is elliptic, some rational representative of $e$ has a quotient
  measure realizing an orbital ratio to the basis distribution.
* If $e$ is nonelliptic, $C.a_{\mathrm{ell}}(e)=0$.
* For every rational representative $p$ of $e$, every quotient measure $m$
  and every nonzero ratio $r$ realized by $m$ at $p$,
  $$C.a_{\mathrm{ell}}(e)=a(p,m)\,r.$$

Now assume `C.EllipticInputs` and the projection at each admissible elliptic
unipotent index. Then the projection holds at every unipotent index.
Let a finite set $B$ index all tagged rational unipotent labels at $S$
bijectively, and let measured lifts $P$ realize this indexing by their
unipotent factors. For $b:B\to\mathbb C$ the equations
$$C.a_{\mathrm{ell}}(e)=\sum_{x\in B} b(x)\,P.\mathrm{coord}(e,x)$$
at every unipotent index $e$ hold exactly when
$b(x)=a(P.\mathrm{rep}(x),P.\mathrm{measure}(x))$ for every $x$.
Here one can use the measured lift itself in the central projection.
There is no additional hypothesis comparing its measure with that of a
previously chosen expansion. Identifying the raw assignment with the
coefficients of a given trace distribution is a separate question.
