# A test for canonical comparison on the orbit

`SectionPoint.extension_of_conjugate` gives a pointwise criterion for
`IsSectionExtension`. Let an invariant map admit a section whose stabilizer
is commutative. Suppose the section orbit maps smoothly, surjectively and
quasi-compactly onto an open. The action space is separated over its base.
Consider a homomorphism from the pullback of the section group to the
universal stabilizer. Suppose that on every test with a transporter from
the section value to a point, the homomorphism acts by conjugation with
that transporter. Then it restricts to canonical transport on the open.

Use `existsUnique_sectionTransport` to obtain the canonical isomorphism.
To compare on points, the two projection computations `input_in_fibre` and
`output_in_fibre` express the section group and stabilizer evaluations in
the common ambient group after pullback. The defining equality of canonical
transport implies the same conjugation formula on points. Injectivity of
the inclusion of the stabilizer now identifies the two maps on each test
carrying a transporter. For the final equality of homomorphisms, take the
universal input pulled back by the orbit cover. Its transporter is the
first coordinate of the orbit. The projection back to the input is faithfully
flat and quasi-compact, so it is an epimorphism.
