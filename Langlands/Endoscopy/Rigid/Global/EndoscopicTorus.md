# Comparing the common torus with the endoscopic dual model

Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations*, §4.2, identifies the endoscopic dual
group with the identity component of the centralizer of the endoscopic
element. This module gives the resulting comparison on ordinary tori
for a global matrix datum with a `CommonLift`.

`endoscopicTorus` conjugates the chosen dual torus embedding back by
the inverse of the conjugator in the lift. Its value on the specified
torus point is the original endoscopic element. Conjugation preserves
the weight diagonalization and the property of being its own
centralizer in the ambient dual group.

The image is connected by the matrix torus description. It contains
the identity and commutes with the endoscopic element, so it lies in
the identity component of the centralizer. It remains its own
centralizer in this subgroup.

`exists_comparison` applies matrix maximal torus conjugacy and the
lattice comparison for diagonalized embeddings inside that endoscopic
dual group. It produces a conjugating element of the subgroup and an
integral lattice equivalence inducing the comparison by precomposition.
`exists_global_comparison` and `exists_local_comparison` specialize this
to the global and local dual models of an ordinary `Realization`.
The local proof uses equality of dual groups under Weil pullback and
localization. These comparisons concern the ordinary tori. Compatibility
with a specified finite central subgroup is a further condition for
passage to quotient tori.
