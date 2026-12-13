# The Witt module of compatible sequences

`DieudonneSystem` isolates the linear algebra of the inverse-limit construction
of Demazure, *Lectures on p-divisible groups*, III §8, printed pp. 70–72,
and Fontaine, *Groupes p-divisibles sur les corps locaux*, III §6, pp. 161–162.
Its restriction maps go down, its injections go up. For $m\le n$, restricting
and then injecting acts by $p^{n-m}$ on level $n$.

Every projection from `sections` is surjective by lifting one step at a time.
If $x_n=0$, exactness gives a unique preimage $y_m$ of $x_{m+n}$ under the
injection from level $m$. To check compatibility for $i\le j$, lift $y_j$
by restriction from $j+n$, multiply that lift by $p^n$, and restrict to
$i+n$. Injectivity at $i$ identifies the restriction of $y_j$ with $y_i$.
The multiplication identity gives $p^ny=x$. This proves `ker_ev` and the
level quotient `levelEquiv`. The projections also show separation. If a
nonzero Witt scalar kills a section, write it as a power of $p$ times a unit.
Injectivity from level $m$ to $m+n$ for every $m$ then gives torsion freeness.

Lift finitely many generators of the first level from a finite free module
through the first projection. This gives a map onto the limit modulo $p$.
Coordinatewise completeness of the free module and separation of the limit
lift surjectivity, proving finite generation. The PID freeness criterion
applies, and the operators and relations on `limit` are componentwise.
Bijective Frobenius descends through the level kernels. Conversely, unique
preimages under bijective level operators form compatible sequences.

`bijective_of_mod` uses the same completeness argument for surjectivity
from a finite module, using a finite free presentation. For injectivity it
repeatedly divides a kernel vector by $p$, cancelling $p$ in the target,
and uses separation in the source. `length_reduction` computes length in a
basis by taking the sum of the lengths of the Witt rings modulo $p^n$.
`descend` is the factorization of a linear map through a surjective linear
map whose kernel it kills, by the first isomorphism theorem.
