# First return on a simple factor

`DescentReturnStatement` concerns a realized geometric row `W` and a
valid cycle `D` for a component $i$ of the second diagram. The first
return is the power of the twist that acts on the selected factor after
one trip around the cycle. Write $\delta$ for this permutation and
$\ell(x)$ for the orbit size of an absolute root $x$ under $\delta$.
The absolute twist period of $x$ is the cycle period times $\ell(x)$.

`Cycle.ReturnBounds` requires the actual relative index $d$ to be
positive. For $n$ vertices of $i$, `rankRoom` bounds $dn$ by $m$ in
$A_{2m}$ and $A_{2m-1}$, by $m-1$ in $D_m$ with involution ($m\ge4$),
by four in $E_6$, and by two for triality on $D_4$. These are the
numbers of orbits of simple roots. Restriction identifies the roots
of each such orbit, and `Cycle.Valid.rank` bounds $dn$ by the rank of
the restricted lattice.

The other conclusions concern all absolute roots of the selected
factor. The Cartan integer $C(x,y)$ pairs $x$ with the coroot of $y$.

* In $A_{2m}$, any root with $\ell(x)=1$ has a half among the
  ambient restricted roots (`Long`).
* In every other shape, no root has a double among the ambient
  restricted roots (`Short` is false).
* In $A_{2m-1}$, $C(x,y)$ is even if both roots have return length one.
* In $D_m$ with involution, $C(x,y)+C(x,\delta y)$ is even when
  $\ell(y)=2$.

These are internal root-system calculations for the exclusions in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.6.1, pp. 377–379. The parity properties reflect the unique
fixed simple root on the odd path and the unique exchanged pair at the
fork. The even path has no fixed simple root, and a fixed root is the
sum of two exchanged roots. A double restriction would force a mate
with pairing $-1$ halfway around the absolute twist orbit. This mate
lies in the same factor because the pairing is nonzero. Outside the
even path, distinct mates are orthogonal for the involutions, and an
order-three return has no orbit of even length.
