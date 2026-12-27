# Local rational classes in monodromy coinvariants

Let $A$ be an ordinary chart at a regular parameter, and let $m$ be an action on
the based datum's underlying root datum. `ActsThrough` requires every local
Galois action in character coordinates to be the weight action of some element
of $m$. This hypothesis is pointwise and needs no choice of a homomorphism
from the local Galois group.

`classPush` sends a local cocharacter to its coordinates under $A$, then to
the coinvariants $Y_m$. To descend this map, take an element representing the
character action of the **inverse** local Galois element. Equivariance of the
pairing and perfection determine the transformed cocharacter in coordinates.
Its projection agrees with the original projection by the coinvariant relation.
`classPush_mk` computes the resulting map on a lift.

The local invariant `index` of a rational class is torsion by local duality.
The same integer kills its image under `classPush`. Thus `fineClass` takes
values in any submodule $P$ identified with the torsion in $Y_m$. In
particular this construction applies when a degree kernel has been proved
to equal that torsion submodule.

Suppose that $A$ evaluates the class weight via a function $f$ on $Y$, and
that an additive character of $P$ has value $f(y)$ whenever the projection
of $y$ belongs to $P$. `eval_fineClass` lifts the local invariant to a
cocharacter and evaluates both sides there using `classWeight_of_lift` and
`fineClass_of_lift`. `asAddChar` writes a character with values in complex
units as an additive character with values in the complex numbers.
