# Twisted descent from volumes of compact open pieces

`TwistedSubmersionStatement` gives a geometric sufficient condition for the
pushforward and fiber identities used in `TwistedPush`, `CompactFiber` and
`TwistedOrbitalDescent`. The model is Varma, *On descent and the generic packet
conjecture*, Theorem 4.5 and Proposition 4.8(a), pp. 127–128, with the first
variable inverted in the description of twisted conjugation.

Let $G,H$ be second countable locally compact Hausdorff groups with left Haar
measures $\mu,\nu$. Let $\theta$ be a continuous automorphism of $G$ and
$\iota:H\to G$ a continuous homomorphism fixed by $\theta$. On
$D=G\times V$ for a conjugation-invariant clopen $V\subset H$ put

$$p(g,m)=g\iota(m)\theta(g)^{-1},\qquad (g,m)\cdot j=(g\iota(j),j^{-1}mj).$$

Assume each nonempty fiber of $p$ in $D$ is one $H$-orbit. For a positive real
$\delta$ require `FiberVolumes`. Every compact clopen subset of $D$ has a
finite disjoint partition into compact clopen sets $W$ with open image. For
each piece there is a compact open subgroup $J\subset H$ such that for every
$x\in W$, $x\cdot j\in W$ precisely when $j\in J$, and

$$\nu(J)\mu(p(W))=\delta(\mu\times\nu)(W).$$

Then there is a bilinear pushforward $P$ of Schwartz–Bruhat tests on the two
groups. Pairing $P(u,b)$ against a test $k$ gives the integral of
$u(g)b(m)k(p(g,m))$ on $D$. Its nonzero locus lies in the image of the
nonzero locus of $u\otimes b$ in $D$, and for every $(g,m)\in D$,

$$P(u,b)(p(g,m))=\delta^{-1}\int_H u(g\iota(j))b(j^{-1}mj)\,d\nu(j).$$

This is a criterion in terms of compact open volumes. Varma identifies the
fiber measure at semisimple points by a differential calculation. Here the
partition and volume hypothesis must hold throughout $D$, and the conclusion
applies to all its points. Computing the moving determinant and verifying the
geometric conditions are separate from the criterion.
