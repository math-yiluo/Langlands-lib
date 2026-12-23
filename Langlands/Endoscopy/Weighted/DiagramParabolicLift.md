# Lifting the direction of the original parabolic

In Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.2,
p. 148, the original Borel lies in the parabolic $P_0$. The barred Borel
lies in the corresponding parabolic of the connected centralizer, whose
Levi is $\bar M$. The subscript $\mathrm{sc}$ there refers to the
ambient barred group.

`DiagramParabolicLift` records the pinned cover, the folding and root
cover data, and compatibility with the original positive roots. Each
barred simple root is the restriction of an original positive root.
The theorem `direction` starts with a dominant cocharacter $x$ of the
original torus fixed by the twist, whose projection is central and
rational on the original endoscopic side. It constructs a
`DiagramParabolicDirection` on the specified cover. Its `position`
therefore supplies `DiagramLeviPosition`.

## Projection and the zero face

Write $x=g(y)$ using the identification of the barred torus with the
connected fixed torus. The lemma `central_iff` evaluates each orbit sum
on this fixed vector. The sum is the orbit length times the value of
one root. Comparing with the barred root formula and cancelling positive
integers gives an equivalence between centrality of the projection and
vanishing of all barred endoscopic roots on $y$.

Let $k$ be the order of the Weyl group of the dual barred root datum,
acting on the cocharacters. The lemma `project` forms
$$
z=k y-\sum_w w y.
$$
Then $z$ belongs to the coroot lattice and every root takes on $z$
exactly $k$ times its value on $y$. In particular the zero face and
the signs are unchanged, including when $y$ is central. This integral
construction requires no invertibility of $k$ in a residue field.

Any root datum automorphism fixing $y$ fixes $z$. Indeed its difference
on $z$ belongs to the coroot lattice and has zero root evaluations.
The Weyl sum vanishes on the former and acts by $k$ on the latter, so
torsion freeness gives the claim. In `rational`, transport and injectivity
on the fixed lattice show that the corrected Galois action fixes $y$,
hence also $z$. Transport back to the quotient gives rationality there
because Weyl corrections act trivially on central cocharacters.

Finally the coroot lattice is the image of the ambient cover on
cocharacters. Lifting $z$ gives the required direction. Dominance
follows from the positive root condition and the root formula above,
and the folding formula supplies compatibility with barred coroots.
