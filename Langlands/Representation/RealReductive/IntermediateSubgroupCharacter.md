# Character of finite-index induction on the regular identity component

Suppose $G$ is a linear real reductive group whose norm-one subgroup is all
of $G$ and whose split Lie component vanishes. Write $H=G^\circ$ and take a
finite-index normal subgroup $U$ containing $H$. The norm-one subgroup of $H$
is also all of $H$. Indeed the split component has the same dimension at the
Lie algebra level, and the connected group with zero split Lie component lies
in its norm-one subgroup.

`componentSliceMeasure` transports the measure on the full slice to $G$,
restricts it to $H$, and pulls it back to the norm-one subgroup of $H$. This
preserves the Haar property by openness of the subgroup and the full-slice
identifications. `componentConjugateTest` pulls a test on $H$ back by
conjugation in $G$. Smoothness follows by extending by zero, conjugating,
and restricting. The conjugation homeomorphism preserves compact support.

`fullSliceCharacter_eq_intermediateSubgroupCharacterSum` assumes a regular
character $Θ$ of a Hilbert representation isometrically intertwined with
finite-index induction from an action $π$ of $U$. On $H$, the restriction of
$π$ agrees with a Hilbert representation with local regular trace density
$θ$ for the indicated measure. For any section $r$ of $G/U$ and regular
$x∈H$, the theorem gives
$$Θ(x)=\sum_{q∈G/U} θ(r(q)^{-1} x r(q)),$$
where the argument on the left is viewed in the full slice.

The proof adapts the local test argument of
`identityComponent_localTrace_sum_of_compressionTraceSum`. Conjugation
preserves regularity by invariance of the Weyl discriminant. Intersecting the
finitely many translates of trace neighborhoods yields an open neighborhood
of $x$ on which both sides are continuous. Extend tests there by zero to $G$
and use `HasTraceOn.of_linearIsometryEquiv` to compute their traces in the
induction model. The pulled-back tests have support in the chosen trace
neighborhoods. Thus `integral_intermediateSubgroupCharacterSum` gives the
same pairing on $H$ as the ambient trace, with the measure changes supplied
by the full-slice identifications. `eqOn_of_fullSlice_test_integrals` gives
the claimed pointwise equality.
