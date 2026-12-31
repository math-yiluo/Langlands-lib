# Computing the second factor from lifts of the restricted roots

For every geometric datum with the [torus correspondence](../TransferFactor/ToralRelativeStatements.md), the proof uses the dual chart and the realization of the diagram. It needs no evaluation of a character on a group outside the class of tori.

`geometricTerms` proves [GeometricTermsStatement](GeometricTerms.md). Apply the root set condition in `Realizes` to each orbit representative. By indivisibility as defined there, it lies in the image of restriction. Choice supplies a simultaneous lift.

For any such lift, use the unit given by regularity of the root argument at the representative. By [invariance of the norms](DualChartProof.md), changing the quotient lift leaves the geometric root norm unchanged, and the allowed dual conjugation leaves the coroot norm unchanged. The two realization equalities now replace both norms by the coordinates of the restricted root. This identifies the geometric argument with the underlying element of the chosen unit.

It remains to compare products over the same orbits. On each orbit, unfold evaluation of the character on the finite root field. Equality of the input units follows on underlying elements from `RestrictedRoots.argument_val`, which transports the four branches of the argument into the coefficient field. Taking the product gives the claimed evaluation.
