# Adic comparison of affine Springer actions

These constructions combine the lifting and stabilizer arguments of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Lemmas 3.5.3–4, pp. 44–45.
They separate the orbit argument from the construction of a vector by
transport along a cameral cover.

For a section $\epsilon$ of an invariant $\chi$, suppose that the section
orbit map is smooth and affine. Let the disc ring be complete for an ideal
$I$. The theorem `SpringerDatum.specialize_conjugator` takes an integral
point $y$ with the invariant of $\epsilon(a)$ and the same reduction
modulo $I$. Projection from the pulled back space identifies the invariant
with $a$ and preserves the reduction equality. The lift in
`AdicOrbit.conjugator` then gives an element of the integral group carrying
$\epsilon(a)$ to $y$ under the specialized action.

`SpringerDatum.Adjoint.actionIsoOfLift` starts with two adjoint data for
the same disc group and centralizer families with commutative represented
stabilizers. Suppose $y$ is in the first integral orbit and comes from
the Lie algebra of the second stabilizer. Then `Conjugates.stabilizer_of_lie`
identifies the stabilizer of $y$ with the second stabilizer. Conjugation by
a chosen transporter induces an isomorphism of the two stabilizer groups.
Under the smoothness, affineness and separation assumptions of
`Adjoint.actionIso` this gives an isomorphism of the local Picard actions
on the full affine Springer functors. A choice of transporter enters this
construction. No uniqueness of the isomorphism is asserted.
