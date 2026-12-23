# Classes in an oriented discrete family

`Frame.OrientedClasses` is the quotient of the Hilbert representations in `OrientedFamily` by the existence of an intertwining continuous linear equivalence. `classSupport` sends a class to its set of discrete occurrences in genuine characters. This is well defined by `discreteSupport_eq_of_equivalent`. It is surjective onto the supports in `IsOrientedSupport` by definition.

Assume now that the real group is topologically connected and satisfies `IsConnectedRealPoints`. Fix a compact Cartan, positive system, and Haar measure. Every class has a witnessing occurrence. Two classes with the same support are equal by `discreteSupport_eq_iff` in `ProductRealCommonOccurrence`, so `classSupportEquiv` is a bijection.

In this setting the Cartan subgroup is connected. The exponential of the Cartan algebra maps continuously into the compact Cartan by commutativity of the algebra. It maps onto the compact Cartan by `compactCartanExponential`, and `connectedCompactCartanEquiv` identifies this group with the Cartan in the norm-one subgroup.

For a frame with independent forms and a section of degree $2(m+1)$ matching a discrete real sum, apply `orientedPartition` with this connectedness result. Substituting representation classes for supports produces `orientedClassPartition` and hence

$$
\#\{\text{oriented family classes}\}\cdot |W_{\mathbb R}|=(m+1)!\,2^m.
$$

This is a count for the discrete family defined by the frame and section. Identification with a normalized packet requires a further argument.
