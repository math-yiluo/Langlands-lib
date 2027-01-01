# Signed roots at the two coroot scales

Fix a triple $T$ with second pinned group $B$, a vertex $i$ of $B$, a
positive rational $a$ and a simultaneous numbering `Numbered T i a k`.
The count $c(x)$ in `DescentGeometry.rootCount` is the number of signed
roots $j$ of $B$ such that $b(j)=x$ and $j$ pairs nontrivially with some
simple coroot in the component of $i$. Both signs contribute. The scale
compares the first coroot at $\tau j$ to the second at $j$ as in
`DescentNumbering`.

`DescentRootCountStatement` asserts the lower bounds `EnoughRoots`.
Here $r=3$ for $G_2$ and $r=2$ in every other row.

| Profile | Lower bound on $c(a)$ | Lower bound on $c(ra)$ |
| --- | --- | --- |
| `BC n` | $2n(n-1)$ | $2n$ |
| `CB n` | $2n$ | $2n(n-1)$ |
| `F4` | $24$ | $24$ |
| `G2` | $6$ | $6$ |

The identity case has no such numbering. The two classical rows agree
in rank two. No upper bounds or vanishing at other scales are asserted.

These are internal counting bounds for the equality argument of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.6.1, pp. 378–379 and III.6.2, p. 382. They come from the root systems of
(2)–(5) on p. 376. In the first system the long roots have the lower
scale. The simple reflections in the numbered component preserve the
scale by the triple correspondence. In types $B_n$ and $C_n$ the two
orbits have the sizes of the signed coordinate axes and the signed sums
on two distinct axes, with lengths interchanged. In $F_4$ the 24 long
roots use two axes and the short roots consist of eight signed axes and
sixteen half sums. In $G_2$ each length gives a hexagon. The lower
bounds allow a comparison after weighting the counts by the geometric
twist periods.
