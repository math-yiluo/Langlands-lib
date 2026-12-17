# Fixed structures on an action groupoid and the mass of twists

`Langlands.Ngo.Counting.coarseTwists` proves
[`CoarseTwistsStatement`](CoarseTwists.md). The comparison uses the
transporter and fixed point conventions of Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §§8.1.2–3, pp. 136–137. Here the group $P$
can be noncommutative. Write $G$ for `actionFrobenius`, which sends
points to their images under $\tau$ and arrow labels to their images
under $\sigma$.

## Recovering fixed structures

`readTwist_isEquivalence` proves full faithfulness and essential
surjectivity of `readTwist`. A morphism of fixed structures is determined
by its underlying arrow in the action groupoid, hence by its label.
Since `readTwist` retains this label, it is faithful.

For fullness, take an arrow with label $h$ between the images $(m,p)$
and $(m',p')$ of two fixed structures. Projecting the equation for the
[action on twisted points](TwistedPoint.md) onto the two coordinates gives
$$
hm=m',\qquad hp\sigma(h)^{-1}=p'.
$$
The first equation gives an arrow $g:m\to m'$ with label $h$. The
second gives $p'\sigma(h)=hp$. These are the labels of the two paths
from $\tau(m)$ to $m'$ in the square for $g$, so the square commutes.
The resulting morphism maps to the original arrow.

Finally, given $(m,p)$, the equation $p\tau(m)=m$ makes $p$ the label of
an arrow $s:\tau(m)\to m$. Every arrow in the action groupoid is
invertible, so `IsoAlgebra.mk` with `asIso s` gives a fixed structure
whose image is the given twisted point.

## Comparing weighted cardinalities

Let $E$ be the resulting equivalence. Given finiteness of the twist
groupoid, [`IsFinite.of_equivalence`](../../CategoryTheory/GroupoidCardinality/Basic.md)
gives finiteness of `IsoAlgebra G`. For the full, essentially surjective
projection $\pi$ with finite inertia kernels, the
[fixed groupoid mass theorem](../../CategoryTheory/FixedGroupoidMassProof.md)
then gives finiteness of `IsoAlgebra F` and the first equality below.
Write $L$ for `IsoAlgebra.mapOfNatIso e`. It sends $s:Fx\to x$ to
$$
G(\pi x) \xrightarrow{e_x} \pi(Fx) \xrightarrow{\pi(s)} \pi x.
$$
For any invariant weight $a$ on the twists over a characteristic-zero
field, apply that theorem to $E^*a$, then use `weightedCard_pullback` for
$E$ to obtain
$$
\operatorname{mass}_{\mathrm{IsoAlgebra}(F)}(L^*E^*a)
=\operatorname{mass}_{\mathrm{IsoAlgebra}(G)}(E^*a)
=\operatorname{mass}_{\mathrm{TwistedGroupoid}}(a).
$$
The iterated pullback is definitionally the weight along `L ⋙ readTwist σ τ he`.
Only the second equality uses an equivalence of groupoids.
