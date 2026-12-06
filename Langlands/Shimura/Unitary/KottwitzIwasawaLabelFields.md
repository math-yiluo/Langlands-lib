# Fields of the labelled geometric coordinates

For a CM label \(i\), `iwasawaLabelField` is the compositum in
\(\overline{\mathbf Q}_p\) of the embedded coefficient field and the
image of the completion of \(K\) selected by \(i\). It is finite when the
coefficient field is finite over \(\mathbf Q_p\).
`coordinatesOver_mem_iwasawaLabelField` uses the agreement of the geometric
and completed-place charts on base-field tensors. On a pure tensor the
coordinate is a product of an embedded coefficient and an entry from
the completion. Addition then gives the result for all tensors.

The fixing subgroup of the compositum consists of the automorphisms
fixing the coefficients and the label. An automorphism fixing the label
fixes the embedded copy of \(K\), and hence the selected completed
factor by the surjectivity of the finite tensor-to-completions map.
Conversely, restriction to \(K\) recovers the label from the completion
embedding. CM conjugation commutes with the Galois permutations. When
an automorphism fixing the coefficients takes \(i\) to its conjugate, it
normalizes the fixing subgroup of the compositum and its square lies in
that subgroup. By the Galois correspondence it restricts to an
involution on the compositum, defined by `iwasawaLabelConjugation`.

If \(K\) is unramified at \(p\) and inertia fixes the coefficient field,
inertia fixes both fields and hence their compositum. The criterion
`ramificationIndex_eq_one_of_inertia_le` gives ramification index one.
For a nonzero element \(x\) of the resulting finite field,
\(p^{\operatorname{ord}(x)}\) has the same order as \(x\), since
\(\operatorname{ord}(p)=1\). Comparing the normalized absolute values,
and then the canonical norms, yields
\(\lVert x\rVert=\lVert p\rVert^{\operatorname{ord}(x)}\) inside
\(\overline{\mathbf Q}_p\).
