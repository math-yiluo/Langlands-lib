# The marked product over an algebraic closure

Let $X$ be a smooth proper geometrically connected curve over a finite
field $k$. Work at a geometric test $f$ over $\Omega=\overline k$ of a
family of parameters with a marked section and a rigidified Picard
representation $Y$. Choose formal coordinates at a finite set of closed
places. Suppose the mark factors through the complement of these places
and the parameter there has image in the open $rs$ of a regular torus
chart. The chart has finite free lattice and the two surjectivities on
the restricted cover and the auxiliary projection.

Use a smooth affine structure group with geometrically connected fibres,
a smooth affine commutative centralizer, an affine invariant map $\chi$
and a stabilizer evaluation giving a gerbe presentation on an open $O$
containing $\chi^{-1}(rs)$. Fix a reference Higgs pair in the fibre at
$f$ and a frame for its restriction at the mark. The frame specifies the
field value used in the framed Higgs groupoid. Choose the full disc frames
by `closedPlaceReferenceSections`.

`geometricDiscPlace` sends a tuple of local Springer points on the family
discs to the class given by the marked gluing construction with Picard
coordinate $1$. Assume also that the reference field, projected from the
whole bundle to the original field space, takes values in $O$. Then
`geometricDiscPresentation` gives `ActionPresentation` for this map and
the corresponding `markedLoopHom` from the loop Picard product to points
of $Y$'s group. The map intertwines the actions, every framed class is a
Picard translate of a class in its image, and every translating element
between two such images lifts uniquely to a loop Picard element carrying
the first tuple to the second.

Three facts allow application of `markedPresentation`.

1. `closedPlacePunctureSections` supplies sections of centralizer torsors
   on the punctures using the torus chart on the complement.
2. `discReferencesRegular_of_global` works over any coefficient test.
   Naturality of the pullback adjunction expresses each reference field
   as the composite of a section with the projected global field, hence
   its image lies in the same open. This is the regularity needed for the
   free orbit argument in constructing the gluing homomorphism.
3. `geometricMark_thin` uses smoothness and geometric connectedness to
   obtain integrality after base change. The marked test is nonempty and
   the complement is open. Apply `fieldFrames_thin_of_chart` with the
   proper smooth projection to $\operatorname{Spec}\Omega$ and the band
   of the gerbe presentation. Between any two framed objects there is at
   most one arrow.
