# Places attached to a parameter

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.1.9, p. 767, defines $S(\mathcal X)$ and $S(\mathcal X,\tilde K)$
using VII.1.6, pp. 760–761. For the finite set $V$ of the coefficient
system we encode the two tests for containment in $V$. As in VII.1.9,
$V$ is understood to contain the ramified places. These predicates test
what happens outside $V$ and do not determine the ramification of the
ambient triplet. The infinite places already belong to $V$ by `Input.arch`.

`Outside` supplies the remaining local coordinates, with restriction on
Galois groups given by the chosen maps of closures. For a lift $(\nu,e)$
of a local representative, write $z=(N\alpha)(\nu)$ in the algebraic
closure of the completion. `RootValue` records each such value and whether
$\alpha$ has type two or three. `LocalUnit` tests that the extended
multiplicative valuation is one. `GoodRoot` requires that $z$ be a unit
and that $z-1$ be a unit when nonzero. In types two and three, $z+1$
must also be a unit when nonzero. `Outside.Good` tests these conditions
(nr1) and (nr2) at every omitted place and for every representative and
lift, using the independence of choices in the source.

`Outside.GoodLevel` adds that the local parameter is realized by a
semisimple point of the chosen twisted hyperspecial space. In the presence
of (nr1) and (nr2), this is the form of (nr3) and (nr4) given by both
directions of the lemma in VII.1.6, p. 761. This formulation uses the
actual chosen level set, stable orbit and local parameter injection. The
lemma relating this formulation to the pinned torus and inertia tests is
not proved here.

`ParameterPlacesStatement` is the implication of VII.1.7(3), p. 765,
used after the theorem in VII.3.3, p. 790. Assume the root comparison
from the proof on p. 765. Each root of the endoscopic group has type one.
Its value is either $z$ or, only in the two-sign case above, $z^2$.
The statement concludes that $S(\mathcal X)\subset V$ implies
$S(\mathcal X')\subset V$ for every $\mathcal X'$ mapping to
$\mathcal X$ in the family. The comparison is a hypothesis on root values
before reduction. It does not assume the conclusion on places.
