# Local Picard actions on section fibres

`SectionSymmetry` packages the data used for Ngô, §§3.3 and 3.5, over
a general base. For an action on $V$ with invariant $\chi:V\to C$ and
section $\epsilon$, it includes the equivariant extension from the
section stabilizer to the universal stabilizer and its comparison on an
open containing the section. It requires separated spaces over the base,
a smooth affine group and a smooth affine commutative section stabilizer.

Given a parameter over a power series ring mapping to this base,
`family` is the specialized comparison on the invariant fibre. Its map
at the reference vector represents the stabilizer by
`comparison_stabilizer`. The functor `picard` uses framed torsors for the
pullback of the section stabilizer. The `action` is the twisting action
on the full affine Springer fibre of the specialized section, natural
on test algebras.

For a self-centralizing Lie chart, `actionIso` takes a `LieTransport`
between two parameters and a map from a power series disc to the test
carrying the parameters. It identifies the resulting Picard functors and
Springer fibres by natural isomorphisms intertwining the twisting actions.
Indeed `LieTransport.conjugates_over` identifies the two specialized
stabilizers by conjugation. The Lie chart and its tautological property
pull back to the disc. `SpringerDatum.Adjoint.actionIso` then applies the
Lie integrality criterion and equivariance of the isomorphism induced by
conjugate stabilizers. This is the action comparison needed after the
centralizer step of Ngô, Lemma 3.5.4.
