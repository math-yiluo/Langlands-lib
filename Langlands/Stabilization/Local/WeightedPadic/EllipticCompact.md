# Compactness of twisted elliptic stabilizers modulo the fixed center

`TraceCriterion.compactEllipticStabilizers` proves `CompactEllipticStabilizers`.
For a strongly regular elliptic point $p$, the full rational twisted stabilizer
has compact image in $A\backslash G(F)$, where $A$ is the subgroup of rational
central elements fixed by the twist. This is the stabilizer compactness used in
`EllipticKernelReduction`.

## Passing from a torus to a compact set of representatives

Let $T$ be a torus, $i:T\to G$ a morphism and $S$ a maximal split subtorus
of $T$. Suppose that every rational cocharacter of $T$ maps its rational points
into $A$ under $i$. The points of $S$ are products of cocharacter values by
`IsSplitTorus.exists_cocharacterPoints_prod`. Thus $i$ maps the image $B$ of
$S(F)$ in $T(F)$ into $A$.

Write $\pi:T(F)\to L$ for the projection onto the rational valuation image.
Its kernel is compact by `rationalValuationImageProjection_ker` and
`torusNormKernelCompactness`. As $T$ is commutative, $S$ is a split component.
Restriction of rational characters to $S$ is injective, so
`finite_rationalValuationQuotient_of_injective` gives finiteness of
$L/\pi(B)$.

The lemma `compact_image_of_valuation` chooses a finite set $D$ of lifts of
this quotient. For $t\in T(F)$ choose $a\in D$ lifting the class of $\pi(t)$.
Then $\pi(ta^{-1})=\pi(b)$ for some $b\in B$. Hence $b^{-1}t$ belongs to the
compact set $(\ker\pi)D$ and $i(b^{-1}t)$ represents the same left coset as
$i(t)$. The image in $A\backslash G(F)$ is therefore the continuous image of
that compact set.

## Applying the argument to the stabilizer

Take $T$ to be the identity component of the algebraic stabilizer model at $p$,
a torus by regularity. Its cocharacters, composed with the inclusion into $G$,
are fixed by the twisted adjoint action at $p$. Ellipticity makes them central.
For each rational point $z$ in such a cocharacter image, centrality changes
$z^{-1}p\,\alpha(z)=p$ into $z^{-1}\alpha(z)=1$. This gives the required
membership in $A$ and proves compactness for the neutral points.

The rational component data give a finite left quotient of the full stabilizer
by the neutral points. `compact_image_of_components` writes the full image as
a finite union of right translates of the neutral image, each compact by
continuity of right translation.
