# Springer data along a disc-valued point

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.2, p. 40, starts
with the value of the Kostant section at an integral invariant. The construction
`specialize` takes a group action over a base scheme, an open of the target
and a disc point of the target. It pulls back the action and the open to
the disc and uses the point as reference section. This works for any such
point, including the composite of an integral invariant with a section of
the invariant morphism.

The adjunction between composition and pullback identifies the value of the
reference section on each test scheme with the composite of the projection
to the disc and the given point. The same adjunction identifies the action
on test points with the original action. Thus an invariant morphism remains
invariant on the disc. The fibre condition is equivalent to equality with
the invariant of the given point on the original target. When the point
comes from a section, `specialize_section_iff` simplifies this value to the
given integral invariant.
