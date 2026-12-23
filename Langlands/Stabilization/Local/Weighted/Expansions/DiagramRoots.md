# Diagram roots and the split isogeny

`DiagramRootsStatement` expresses the calculation of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, I, II.3.8 (1), pp. 292–293,
using the four cases defining $B$ in II.1.11, p. 226. It starts with a
`DiagramAmbient` and `DiagramRootCover` for the centralizer. The first
conclusion is the integral identity

$$
 \alpha'(\pi(gz))=B(\alpha')\,\alpha(gz)
$$

for some ambient root $\alpha$ for each centralizer root $\alpha'$ and
all cocharacters $z$ of the fixed torus. Here $\pi$ is the quotient map
and $g$ includes the fixed lattice. The comparison uses the four rows of
`DiagramRootTable`. Let $r$ denote the restriction of its ambient root
and $d_0$ its orbit length.

| II.1.11 | Row | Pullback of the centralizer root | `multiplier` $= B$ | Restriction after scaling |
|---|---|---|---|---|
| (a) | `typeOne` | $d_0 r$ | $d_0$ | $r$ |
| (b) | `typeTwoPlus` | $2d_0 r$ | $2d_0$ | $r$ |
| (c) | `typeTwoMinus` | $2d_0 r$ | $d_0$ | $2r$ |
| (d) | `typeThree` | $d_0 r$ | $d_0$ | $r$ |

In (c) a multipliable restriction supplies an ambient root restricting
to $2r$. In (d) the table uses an indivisible type 2 summand of the
printed type 3 root. The type 3 root restricts to $2r$ and has period
$d_0/2$, so the printed $2n_\alpha$ is exactly $d_0$.

For split cocharacters $y_i,y'_k$ take the matrix $M$ given by
$\pi(g y_i)=\sum_k M_{ki} y'_k$. Assume an integral matrix $L$ inverse
to $M$ up to a positive factor $d$ on both sides. Take any positive
common denominator $N$ divisible by all row multipliers. `sourceNumerators`
uses $N$ times the restricted ambient roots. `targetNumerators` uses
$N/B(\alpha')$ times the restricted centralizer roots. Both sets discard
zero and repetitions. `integralPull` is the integral linear map $M^t$.
The second conclusion sends the latter set injectively into the former,
embeds the integral lattices and sends length-$n$ classes to length-$n$
classes. On Haar germs over a non-archimedean local field of characteristic
zero it gives the equivalence by precomposition with `torusMap M`, taking
`rationalU` into the corresponding space on the source side. Both sides use
the residue-normalized absolute value.

This is the calculation for a given diagram and compatible split coordinates.
It does not construct the diagram from a stable semisimple class or identify
all elliptic data producing these coordinates.
