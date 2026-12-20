# Matching roots through the simply connected cover

For a diagram with second centralizer datum $G$, let $E$ be its simply
connected derived datum and $H$ the barred endoscopic datum. The diagram
has cocharacter maps $H\xrightarrow{h} E\xrightarrow{e} G$ with $h$ an
isomorphism of lattices. In `DiagramRootCover`, `idx` identifies the
indices of $E$ and $G$, with the roots pulled back and the coroots pushed
forward along $e$. The coroot of each root of $B$ maps under $e_2$ to
the $h$-image of its corresponding coroot in $H$. Finally `row` requires
each [root table](DiagramRootScale.md) entry to use an indivisible
representative of the stated period, multipliable exactly outside type 1.
Here the type 3 entry uses the underlying type 2 representative as in
Waldspurger, *Endoscopie tordue sur un corps local* (2006 manuscript),
§3.3, p. 28.

## Matching on the neutral system

Under the [folding conditions](DiagramFolding.md), `barred_coroot`
identifies the second coroot formula of the table with the inclusion of
the coroot of `barredIndex i` in the ambient lattice. In the type 2
negative case the doubled root has coroot the single orbit sum. In the
three remaining cases the root is single, and the coroot multiplier is
$1$ for type 1 and $2$ otherwise.

`mate` sends each root of $H$ back along the two index bijections to a
table entry, then lifts its barred index to $E$. The second root identity
and the cover's root formula identify the roots along $h$. Applying the
injective ambient inclusion to the coroots and using `barred_coroot`
identifies their images. This proves `mate_matches` and injectivity.
With the hypotheses of [the neutral image theorem](DiagramNeutral.md),
`DiagramRootCover.neutral_iff` says that the restricted dual point takes
value $1$ on a coroot of $E$ exactly when the corresponding root and
coroot match a pair in $H$. The reverse implication uses injectivity of
the coroot map to identify any matching pair with the one just constructed.

## Matching Lie points

`root_value` and `mate_value` extend the integral root identities to Lie
points by tensor induction. Regularity on $E$ is equivalent to regularity
of the image on $G$, and implies regularity on $H$ for a point transported
by $h$. Finally `barred_coordinates` identifies the image under $e h$ of
the barred coordinates $(x,y)$ with the second coordinates $(x,y,0)$.
This follows by distributing the two linear maps over the summands and
cancelling $h h^{-1}$ on the first summand.
