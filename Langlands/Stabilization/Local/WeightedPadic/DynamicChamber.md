# Dynamic parabolics and equality of rational radicals

`SchemeParabolic.IsDynamic A ν` records that the inclusion of `A` represents the
parabolic functor of the ambient cocharacter $ν$ and that the composite from its
unipotent radical represents the unipotent functor of the same $ν$.
`IsDynamic.points` evaluates the latter representation at the base scheme to
identify `A.points` with the dynamic unipotent subgroup on rational points.

## Constructing a parabolic with the prescribed Levi

In `SchemeParabolic.exists_dynamic`, the ambient cocharacter factors through
the Levi inclusion of `L`. Its lift is central in the Levi and fixed by the
Levi twist. Assume that the Levi inclusion represents the centralizer of the
ambient cocharacter. The construction uses `twistedParabolicModel` for this
cocharacter, retaining its parabolic, Levi decomposition and two representation
properties.

To obtain the required twisted actions, consider a rational point of the Levi.
The twist fixes the lifted cocharacter and the inner automorphism from the
point fixes it by centrality. The compatibility `LeviCoordinates.leviSquare`
then shows that the corresponding twisted adjoint action in the ambient group
fixes the ambient cocharacter. Thus the action of the model applies for each
point. The chart's origin and point identities yield the required square.

## Comparing coordinates

An isomorphism between parabolics over the ambient group transports a geometric
unipotent radical to a geometric unipotent radical. Greatestness identifies the
two radical images as subgroup functors in the second parabolic. Composing
with its inclusion and evaluating at the base scheme gives the same subgroup
of ambient rational points. `SchemeParabolic.points_eq` applies this comparison
to a scheme parabolic and a chart. `chartRadical_eq` applies it to two charts.

`leviMap_eq` recovers equality of the two composite Levi morphisms from equality
of their point inclusions. The reductive Levi is smooth, hence reduced, and
its rational points are dense by the local field density theorem for smooth
connected affine groups. The chart point identities therefore suffice to
check equality of the morphisms.
