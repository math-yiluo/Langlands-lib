# Lie integrality and comparison of Picard actions

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.5, pp. 43–45,
uses the centralizers of two Kostant sections to compare affine Springer
fibres. This module gives the Lie integrality criterion of Lemma 3.5.3
in the framed torsor formulation and the implication from conjugate
stabilizers to isomorphic actions.

`SpringerDatum.Adjoint` packages Lie coordinates and the fact that
the infinitesimal element attached to a vector fixes that vector.
`ofSpecialize` constructs these data for a disc specialization of the
adjoint action of an affine group locally of finite type over a field.

Let a centralizer family over the characteristic fibre have reference
homomorphism \(\theta:J\to G\) representing the stabilizer of the
reference section. `detectedBy` uses the stabilizer to lift that section
to the Lie kernel of \(J\). The differential of any integral action then
gives a Springer section. With the extension of the action supplied by
the family, `mem_fibre_iff` characterizes membership by the existence of
integral sections for every global element of \(\operatorname{Lie} J\).
This works over every test algebra, including for nontrivial torsors.

`actionIso` takes two such families with smooth affine commutative
stabilizers. The ambient group is affine, flat and locally of finite
presentation, and both spaces and invariant targets are separated over
the disc. Given an integral conjugation of the two homomorphisms,
apply `Conjugates.actionIso` with the two detection results. The
isomorphism on fibres is the change of frame, equivariant for extension
of structure group on the local Picard functors. The existence of the
integral conjugation is a hypothesis.
