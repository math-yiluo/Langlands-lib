# The split torus of a fixed Levi flat

This is a character-lattice construction of the central coordinates
used for deformation in Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.1.7(1), pp. 10–11 and
II.4.7(5)–II.4.8, pp. 308–309. It relates the fixed flats of
`FixedRootCoordinates` to the group scheme maps used with
`ShiftCoordinates`.

## The embedding

Work over a field $K$. Choose a split torus $A$, an identification $r$
of the absolute character lattice $X$ with $X^*(A)$, real cocharacter
coordinates $e$, an action $\sigma$ and a set $M$ of root indices.
Let $L$ be the image of $X$ under restriction to the fixed Levi flat.
Take a basis $b$ of $L$ indexed by $I$ and a split torus $C$ with
character coordinates $X^*(C)\simeq\mathbb Z^I$.

`centerPull` sends $r(x)$ to the character of $C$ whose coordinates
are the coefficients of the image of $x$ in $b$. Split torus duality
gives `centerMap` from $C$ to $A$ with this pullback. For finite $I$,
every coordinate tuple is the coefficient vector of some element of
$L$, hence comes from $X$. This proves surjectivity of the character
pullback, so `centerMap_closed` gives a closed immersion.

A root belonging to $M$ restricts to zero by the definition of the
flat. If a torus endomorphism induces the action of a given $\sigma(g)$
on $X$, it fixes `centerMap` by evaluation on the fixed flat and
separation by characters.

## Adjoint roots and the diagram matrix

Suppose $A$ acts through a map to an affine group scheme locally of
finite type. Assume its adjoint roots are exactly the images under $r$
of the absolute roots. For an invariant cut and a root set on the
relative system, `centerMap_roots` identifies membership among the
adjoint roots after restriction with membership of the coordinate vector
in the logarithmic arrangement. `mem_roots_comp_iff` gives precisely
the nonzero restrictions. `characters_eq` computes the same set by
removing the zero label from the image of the absolute roots.

For two such lattice constructions suppose that vanishing on the
target flat is equivalent to vanishing after diagram pullback on the
source flat. Let $L_0$ be the map on ambient torus characters, agreeing
with the diagram pullback under the two identifications. Then
`Diagram.centerMap_restriction` computes restriction after $L_0$ by
applying `pullChar` with `Diagram.matrix` to the target restriction.
The proof uses `rows_apply` and `pull_image`. The ambient lattice
identifications and the vanishing equivalence are inputs. No descent
of the tori to a smaller field is asserted.
