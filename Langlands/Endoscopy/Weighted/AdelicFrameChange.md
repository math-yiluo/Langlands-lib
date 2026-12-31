# Change of coefficients for adelic frames

Let $Y$ be a scheme over $S$ with a frame diagram $L$, and let $f$ be an
endomorphism of $Y$ over $S$. A `FrameDiagram.Change` specifies morphisms
on the generic test, each disc and each puncture over $f$, commuting with
the two maps from each puncture. Indices are kept fixed. For a group
scheme $G$ over $S$ it induces `Change.adeles`, an endomorphism of the
restricted transitions for $G_Y$.

`Change.realizes` states that if $F$ is a $G_Y$-torsor with transitions
$a$, the reindexed torsor along $f$ admits the transformed transitions.
This is the functoriality needed to compare coefficient actions on
Picard points with those on restricted products.

The construction uses two descriptions of pullback. For a test $T$,
view a $G_Y$-point as a morphism to $G$ over $S$ and precompose with the
specified map on $T$. This gives `scalar`. For a frame, compose with the
test map over $f$ and lift through the pullback adjunction to get
`sectionMap`. These operations commute with restriction along the legs of
the diagram. To see they respect the action, project to the original torsor
and compare the group sections after both base changes. The canonical
comparison of the two pullback groups induces the identity on their values
in $G$, which proves `scalar_compare`. Equivariance of projection and the
universal property of pullback now give `sectionMap_smul`.

The disc squares carry each integral extension to an integral extension,
so the puncture maps act on restricted tuples. Applying the action formula
and the two restriction identities to each frame equation proves the claim.
