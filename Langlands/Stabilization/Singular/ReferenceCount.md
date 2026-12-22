# The multiplicity at the reference centralizer

Let $J,G$ be connected reductive groups over a number field, with an
inner identification from $J$ to $G$. Suppose the derived group of $G$
is simply connected. Let $y\in J(F)$ have connected reductive centralizer
$j:P\to J$ satisfying the relative ellipticity criterion. Write $z$ for
the geometric class of its image in $G$.

`ReferenceCountStatement` uses `CocenterHasseDuality` for the centralizers
of the rational points of $G$ above $z$. This hypothesis is the Hasse
duality comparison with torus targets in `EllipticMultiplicity`.
The assertion identifies the dual-centre factors of $G$ and $J$ and
gives finiteness of the relative Kottwitz group $K(P/J)$.
For every rational lift $x$ of $z$ it gives a smooth geometrically
connected centralizer $i:I\to G$, finiteness of the relative Hasse
kernel, and the equality
$$
\tau_1(P)\,\big|\ker^1(F,I\to G)\big|=\tau_1(G)\,|K(P/J)|.
$$
Here $\tau_1$ denotes `relativeTamagawa`, the rational dual-centre
factor, viewed in $\mathbb R$ for the count. The group and factors on
the right are independent of $x$. The formulation in terms of
`Elliptic.CentralizerCount` permits an empty rational fibre.

This is the multiplicity comparison for the passage from rational
classes to adelic classes in Kottwitz, *Stable trace formula: elliptic
singular terms* (1986), §9.6, pp. 394–395, equations (9.6.2)–(9.6.3)
and the subsequent order calculation. The statement concerns the count
used in this passage. Orbital integrals and the obstruction character
average enter separately.
