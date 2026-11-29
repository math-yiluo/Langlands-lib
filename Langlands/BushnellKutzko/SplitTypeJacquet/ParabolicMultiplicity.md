# Multiplicity spaces for two parabolic pullbacks

`finite_multiplicitySpace_of_isAdmissible` considers a group homomorphism
\(q:G\to D\) with open kernel. Restriction to this kernel preserves
admissibility. The smooth source representation restricts to one of finite
type because it is finite-dimensional over \(\mathbf C\). The resulting
space of intertwiners on \(\ker q\) is finite-dimensional by admissibility,
and `multiplicitySpaceEquiv` transfers this property to `MultiplicitySpace`.

`parabolicHomModelEquiv` uses the action of a conjugating element on a
representation of a finite general linear group to remove the conjugation
from a parabolic pullback. The finite coordinate-model equivalence then
identifies its target with the restriction of `FiniteRep.ofRepresentation`.

`exists_tprodIntertwiner_of_labels_eq` treats two inverse images of finite
parabolics in a common quotient. The commuting maps may use different
conjugates of the standard parabolic inclusions. Each tensor-source
intertwiner space is identified by `multiplicityCurry` and
`parabolicHomModelEquiv` with a parabolic Hom space into the same finite
coordinate model. `finrank_parabolicHom_eq_of_labels_eq` equates their
dimensions when the cuspidal label multisets agree. Positive dimension
therefore carries nonzero containment from the first inverse image to
the second.

This finite Harish–Chandra argument is used for reordering the cuspidal
factors in the context of Bushnell and Kutzko, *The admissible dual of GL(N)
via compact open subgroups* (1993), (8.3.4)–(8.3.5), printed pp. 291–294.
Literature ID `bushnell-kutzko-1993-admissible-dual-gln`.
SHA-256 `811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`.
