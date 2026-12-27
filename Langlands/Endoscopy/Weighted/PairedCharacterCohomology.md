# Character cohomology and cocharacter coinvariants

Let $D$ be a based datum with character and cocharacter lattices $X,Y$,
and let $\rho$ be a homomorphism from a group $\Gamma$ to automorphisms of
its root pairing. `action` is the left action on $X$, written multiplicatively
for the cocycles of `TwistedConjugacy`. `Classes` is its algebraic first
cohomology. For finite $\Gamma$, `card_classes` proves

$$
 |H^1(\Gamma,X)|=|\operatorname{tors}(Y_\Gamma)|.
$$

This derives the cohomological interpretation of the torsion factor used in
`PairedTraceCenters` when the equations are the coinvariant relations.
The calculation concerns the finite action alone and makes no assertion
about adelic volumes.

Write $c_g$ for the transpose on $Y$ of the given action of $g$ on $X$.
Here $c_{gk}=c_k c_g$. The relation subgroup $R$ is `centerRelations D ρ ∅`,
spanned by $y-c_g^{-1}y$, equivalently by $c_g y-y$. The annihilator $T$
of $R$ in the complex torus consists of invariant points. Lift $t\in T$
through $e(s)=\exp(2\pi i s)$ to an additive $l:Y\to\mathbb C$ by
projectivity. The differences $l(c_g y)-l(y)$ are integral. Perfectness of
the lattice pairing gives characters $z_g$ with these evaluations and the
composition law gives $z_{gk}=z_g+g z_k$. Changing the lift adds an integral
character to $l$, so it changes $z$ by a coboundary. Adding lifts proves
that `boundary` is a homomorphism from $T$ to $H^1(\Gamma,X)$.

For a cocycle $z$, take
$$
 l(y)=-\frac{1}{|\Gamma|}\sum_{k\in\Gamma}\langle z_k,y\rangle.
$$
Reindexing by $k\mapsto gk$ and applying the cocycle law gives the required
differences. Thus $e\circ l$ belongs to $T$ and maps to the class of $z$.

If the class is trivial, subtract a character from $l$ to make it invariant.
The adjusted lift kills $R$ and hence its saturation since $\mathbb C$ has
no additive torsion. Conversely `log_vanishing` from
`DualNeutralAnnihilatorProof` supplies an additive logarithm killing $R$ for
every point annihilating the saturation. Dividing by $2\pi i$ gives a lift
with zero cocycle. This identifies the kernel. Its index in $T$ equals
$[\operatorname{sat} R:R]$ by `annihilatorQuotient`, and
`CenterPresentation.saturation_index` identifies this last index with the
order of the torsion in $Y/R$.
