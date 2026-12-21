# Ellipticity when the split centre is trivial

The split-centre test used in the geometric weights of James Arthur,
*A stable trace formula II. Global descent formulas*, §1, pp. 12–14,
is expressed in `Descent.Weights` by `IsElliptic`. The orbital classes
of *A stable trace formula I. General expansions*, §1, pp. 16–19, use
`Component.Elliptic` in `OrbitalClasses`. The following comparison is a
derived criterion for passing from the first predicate to the second.

## Central cocharacters

For a group scheme $G$ over a field $F$, `HasTrivialSplitCenter G` means
that every central $F$-homomorphism $\mathbb G_m\to G$ is zero. This holds
for semisimple groups. Indeed, the homomorphism factors through the finite
centre. By `finiteHom_cancel` the lift agrees with the zero homomorphism,
since the source is smooth, connected and affine and the two maps agree
after composition with the finite structure map of the centre.

For a connected reductive $G$ with this vanishing, the trivial torus is
a split component. To see maximality, let $i:A\to G$ be any central split
subtorus. All cocharacters of $A$ become zero under $i$, hence are zero by
monicity. The identity and the zero endomorphism of $A$ therefore agree by
`IsSplitTorus.hom_ext_of_cocharacters_over_field`. Any map from the trivial
torus to $A$ has the zero map as inverse, as required by `IsSplitComponent`.

## A common split component

Suppose $F$ has characteristic zero and $G$ has trivial split centre.
For a section $s$, `TrivialQuotient.isElliptic_iff` identifies the descent
condition with vanishing of central cocharacters of the neutral centralizer.
Indeed their composites with the inclusion must be central in $G$, hence
zero. The inclusion is closed and so can be cancelled. Conversely, zero
cocharacters have central image.

For a semisimple $s$ with connected reductive neutral centralizer,
`TrivialQuotient.elliptic_of_isElliptic` now takes the trivial torus as a
split component of the centralizer. Its composite with the inclusion is the
unique map from the trivial torus into $G$, already a split component there.
This supplies the common torus required by `Component.Elliptic`.
