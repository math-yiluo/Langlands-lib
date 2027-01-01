# An open test for equality of geometric components

Let $F$ be a presheaf of sets on schemes over $B$. Fix a family on a
smooth scheme $U$ over $B$ giving a `FamilyAtlas F`. For each family on a
test $T$, this provides a scheme mapping to $U$ and smoothly and
surjectively to $T$ with coinciding induced families. Every pair of maps
to $U$ and $T$ giving equal families lifts to this scheme. The lift need
not be unique. In particular this condition makes sense for a presheaf of
isomorphism classes.

`SmoothAtlasComponentsStatement` concerns two sections over $B$. Their
restrictions at a geometric point $b$ with values in an algebraically
closed field $\Omega$ give elements of `familyComponents F b`. This
quotient identifies the restrictions of a family along any two rational
sections of a connected parameter scheme over $\Omega$ above $b$, and
allows chains of these identifications. There is one open of $B$ such
that for every $b$ the two classes agree exactly when the image point
belongs to that open.

This is a derived criterion for the passage from smooth families to
component sheaves used in Ngô, *Le lemme fondamental pour les algèbres de
Lie* (2010), §4.3.5 and the opening of §5.5, p. 98. Applied on each étale
test base, it provides the open comparison needed for component values
once one supplies a smooth atlas and identifies the geometric quotients.
The statement assumes the atlas. It uses no group law, rigidification,
representability of the presheaf or smoothness of the base.
