# The unshifted trace when the twist inverts the split centre

Arthur's discrete term (3.1.1) enters (3.2.3) at a given radius.
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.5.1, pp. 1204–1206, use both a virtual trace at frequency zero
and a height coefficient. In general the latter involves an integral.
`HeckeOriginStatement` gives the comparison for a twist acting by inversion
on the canonical positive split centre. This is a geometric hypothesis on
the adelic group. For instance `Spectral.Pinned.theta_centre` gives this
action for the pinned split general linear group of positive degree.

## The height and the operators

`HeckeOrigin.height_zero` proves that the height space of the discrete
model is trivial. Given a height \(x\), take a central point whose logarithm
is the embedded \(x\), using the logarithm isomorphism on the positive
split centre. The involution negates this logarithm, whereas its projection
is invariant. Thus \(x=-x\) in a real vector space.

`integral_at_zero` proves that integration is evaluation at zero. The
parallelepiped of the standard orthonormal basis is nonempty and hence the
whole space, and has volume one. By `selected_reference`, selection at a
pair replaces the initial selection on the proper terms. The induction
spaces, transport and standard return operators are unchanged. The lemma
`coefficient_value` transports the label along the equality of smooth
dimensions, removes the phase at zero, evaluates the integral and applies
`trace_piDisc` to compare the main term and the remainders. It works for
every pair and does not use any Satake parametrization.

## The spectral labels

The construction `levi` retains the induction data, datum and proper family
of `AdelicDiscreteModel`. A `Display` at \(V\) lists at least the pairs
with nonzero coefficient vector `S.part d V ν c`. Each has a compatible
Satake family realizing its outside character, including the values on
single-place cosets used by `joint`. The statement assumes `M.Realizes`
from the discrete spectral comparison. It identifies the joint coefficient
with the unshifted value on the same function and gives `PairTrace` for
unit factors outside \(V\). Omitted parts have zero coefficient vector.

The final implication gives `HeckeLevi.Cofinal` from `AtLevels`. The latter
requires displays and the fixed-radius trace formula inputs `AtRadius` at
arbitrarily large levels. Those inputs include absolute bounds, the radius
expansion, spherical eigenrelations and finite support of the families for
each test and radius. The construction assumes these analytic and Satake
inputs from the Trace Formula and Endoscopy programmes.
