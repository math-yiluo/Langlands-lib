# Changing the compact picture for an unramified family

The compact realization is useful for the same-Levi operators of
Arthur, *The Endoscopic Classification of Representations*, §2.3,
pp. 82–83. One can use different compact subgroups in different
arguments if the associated flat families admit finite analytic
expansions in each other's pictures. This module proves that change
of picture for the unramified twists of a fixed representation by a
fixed height homomorphism, with finitely many coordinates.

## Finite expansions

`LeviParabolic.ExpandsAlong` describes a finite linear combination
of flat families whose coefficients are analytic at all points of a set
$U$. Equality with the given section family is required eventually along
a filter. Thus for holomorphy at $t$ one uses $U=\{t\}$ and the
neighbourhood filter of $t$. For meromorphy after multiplication by a
denominator $D$, take $U$ to be the whole space and use the principal
filter of the set where $D$ is nonzero. `ExpandsAlong.map` passes an
expansion through a family of linear maps when the images of flat
families expand in the target picture. The proof intersects finitely
many eventual conditions and reindexes the resulting double sum.

## Two compact subgroups

For each relevant parabolic $P$ assume `P.HeightData K H` and
`P.HeightData L H`. Both $K$ and $L$ are compact open subgroups giving
Iwasawa decompositions, and $H$ is trivial on the Levi projections of
the intersections of the parabolic with either subgroup.
`Flat.changeCompact` restricts a $K$-flat family to $L$. The Iwasawa
height for $K$ is locally constant by right $K$-invariance and therefore
takes only finitely many values on $L$. At each such level the family
is the value at zero times an entire unramified character in the
parameter. `flatExpansion_of_levels` uses the injective restriction map
at zero, a linear left inverse and flat extension for $L$ to convert
these level formulas into an expansion by $L$-flat sections.

To change a holomorphic or meromorphic entry from $K$ to $L$, expand
an $L$-flat input in the $K$ picture, apply the given expansion there
and expand the resulting $K$-flat output sections in the $L$ picture.
This preserves the denominator in the meromorphic case. Applied to
every member of the fixed parabolic set, this proves the change of
`HolomorphicAt`, `MeromorphicOn`, `AdjacentNormalization` and
`IsNormalizedValue`. In the last two cases the same holomorphic
representatives and the same sets of agreement work.

Finally `SameLeviFamily.normalizedValue_changeCompact` identifies the
chosen families everywhere. The predicates on possible values are
equal by change of picture in both directions and extensionality.
The choice with extension by zero, including its zero fallback in the
absence of a witness, is a function of this predicate for fixed
parabolic set. The equality alone does not assert existence of a
normalized value.
