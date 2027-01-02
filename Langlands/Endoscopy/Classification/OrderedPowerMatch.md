# Measured comparison in the matrix chamber

`LocalGroup.Cut.PowerData.Match` gives point and normalization conditions
on a Levi orbit $x$ and an ambient orbit $y$ at power $k$ of the chosen
central element. Write $m$ for the translated Levi representative and
$r$ for its chart root. Both centralizers have unit volume on their
compact parts inside the respective identity components. The point $m$
lies in the matrix chamber, its inclusion is conjugate to the ambient
point by the identity component, and the discriminant multipliers satisfy
$D_y r=D_x$. Either the acting subgroup is the identity component or
the identity component has index two, the central element belongs to
it, and the original Levi point lies outside it.

`Match.inChamber` derives `Descent.InChamber` from these conditions and
`OrbitLiftStatement`. First, `UnitCore.translate` uses equality of the
centralizers to preserve compactness and `Orbit.translate_compact_volume`
to preserve unit volume. In the index two case, multiplying by the central
power preserves the outside component. The transporter comparison of
`OrderedPowerLevel` tests the full centralizer in the acting group and
hence also its identity component elements. The chamber Jacobian $a$
satisfies $r^2 a=1$, so $D_y=D_x r a$ as required for the extension.
The second part of `OrbitLiftStatement` gives a measured extension at the
included point. Its discriminant agrees with the ambient multiplier.
Reverse the given conjugacy and use the first part of that statement
to obtain the ambient measure correspondence.

This internal reduction uses the chart conventions of `OrderedOrbitLift`
and `OrderedChamberLists`. It keeps the discriminant comparison separate
from the transfer factor and makes no assertion about the availability
of norm coordinates on arbitrary cuts.
