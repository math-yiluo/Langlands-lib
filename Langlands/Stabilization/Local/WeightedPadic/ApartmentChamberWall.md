# Walls in a fixed split apartment

`ApartmentChamberWallStatement` isolates the wall construction used by
`ChamberGeometry`. Work over a nonarchimedean local field, with a source
Levi $M$ in $X$, a maximal split torus of $M$ with its given embedding in
$X$, a based action on that torus, an ambient metric, and a Euclidean model
of the fixed apartment. The Levi flat is the inverse image of the central
directions of $M$. Assume a chamber frame whose projection from character
functionals preserves the inner product against every vector in this flat
when evaluated on the torus apartment.

Assume also that every face has a point represented by an integral
cocharacter with the prescribed positive root set. Its image in $M$ must
be central and fixed under the twist, and the cocharacter must be fixed
under the based action. For any adjacent chambers, take a cocharacter fixed
under this action whose ambient centralizer is represented by the given
Levi inclusion. Then `ChamberWall` is inhabited for these data. In
particular there is an intermediate Levi for the common face, with its
torus embedding, restricted action and centralizer representations. If the
image of $m$ in that Levi has trivial local height, the height of $m$ in
the frame belongs to the line of the specified normal.

This is an internal geometric consequence of identifying the intermediate
center with the flat of the common face and using orthogonality of the
kernel of character evaluation. It supplies the line condition used before
the determinant sign test in `ChamberGeometry.positive`.
