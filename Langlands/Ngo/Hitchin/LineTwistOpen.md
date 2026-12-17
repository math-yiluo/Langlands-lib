# Dilation-invariant opens on twists by a line bundle

In Ngô, *Le lemme fondamental pour les algèbres de Lie* (2010), §§4.2.3 and
4.5, the complement of the discriminant in the line bundle twist is used to
define the generically regular semisimple locus. This module derives the
general construction for an open $U$ of a scheme $C$ with dilation $\delta$
over $Y$ and a twist $T$ by a line bundle $D$ on $Y$.

`Dilation.Stable` asks that the inverse image of $U$ by any test point of
$C$ be unchanged upon scaling by a unit on the test. `LineTwist.twistOpen`
takes the union, over open immersions into the twist with a frame for $D$,
of the images of the inverse images of $U$ in these frames.

Every point has such a neighborhood by pulling back a trivializing open of
$D$. To compare two framed tests at points with the same image, choose a
point above the pair in the scheme fibre product. There the transition
between frames acts by a unit, so stability implies that membership in $U$
agrees. This proves `LineTwist.preimage_twistOpen` for arbitrary framed
tests and gives `LineTwist.twistOpen_unique`. Applying the formula to the
universal point after base change gives `LineTwist.chartIso_twistOpen`,
which identifies the two opens under the scheme isomorphism of a frame.
