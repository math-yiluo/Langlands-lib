# Specializing the generic Cartan chart identity

A formal arc with Cartan constant coefficient has root coordinates divisible
by the formal parameter. Assign these quotients to the generic root variables
and assign the full Cartan coordinates to the generic Cartan variables. The
assignment extends to the root localization when all root values of the
constant coefficient are units.

`LieRootChart.Data.exists_cartanArc_of_polynomial` specializes the inverse
chart and its polynomial identity by identifying the formal parameters.
The specialized exponentials carry a Cartan arc to the given arc, and the
two polynomial evaluations agree. This transfers the generic identity in
the formal-chart proof of Chevalley restriction to arcs over commutative
coefficient rings.
