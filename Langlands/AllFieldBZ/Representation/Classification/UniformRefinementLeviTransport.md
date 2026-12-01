# Nested tensor transport to a uniform Levi

Let the target have blocks of size \(r\). For a minimal representative whose
source refinement sizes are all divisible by \(r\), `source_size_eq_of_dvd`
shows that each positive source piece has size \(r\). `refinementBlockEquiv`
pairs these pieces with the uniform target blocks.

`uniformRefinementTensorEquiv` uses `FiniteTensor.glRefinementEquiv` to
identify the target external tensor with the nested tensor over the source
pieces, transporting each factor along its size equality. The identity
`flattenedLeviProductEquiv_leviConjugation_symm` computes inverse Weyl
conjugation in the flattened Levi coordinates. Substituting it into the
intertwining identity of `glRefinementEquiv` gives the equivalence of actions
on the target Levi. This implements the tensor reindexing in the block-matrix
form of the geometric lemma in Zelevinsky (1980), §1.6, pp. 171–172.
