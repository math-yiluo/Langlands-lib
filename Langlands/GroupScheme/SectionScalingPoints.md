# Points and evaluation for the lifting problem

For the lifting construction of `SectionScalingStatement`, a point of
the total space of the section group is determined by a parameter and
an element of the ambient group. `Scaling.pack` forms the point from
such a pair when the element fixes the corresponding section value.
The projection identities and `Scaling.ext` follow from the two
pullbacks defining the section group and the stabilizer.

`Scaling.eval` evaluates the comparison at any point over the parameter.
It is natural in the test scheme and fixes that point by the definition
of the stabilizer. On the section it recovers the original element of
the ambient group by `IsSectionExtension.value_at_section`. On a fixed
fibre it is a group homomorphism. `Scaling.evalHom` constructs this map
by transporting points along the pullback adjunctions and composing
with the group morphism into the ambient group. The formulas agree
after projection to the two factors of the pullback.
