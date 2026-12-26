# Counting by one Levi factor

The module proves `InducedWhittakerStatement` as `inducedWhittaker`. Four
intermediate results are public so that the exact dimensions and linear
equivalences can be used separately: `InducedWhittaker.heredity`,
`InducedWhittaker.pieces`, `InducedWhittaker.fullDim` and
`InducedWhittaker.innerDim`.

`InducedWhittaker.slice` fixes a vector $x$ at which a generator $\omega$
of the first Whittaker line has value one. Evaluation on $x\otimes w$
gives a map from product functionals to residual functionals. If all
these values vanish, each slice with the second argument fixed is a
multiple of $\omega$ vanishing at $x$. Thus it vanishes everywhere,
and pure tensors span. Conversely a residual functional $\ell$ extends
by the formula $\omega(v)\ell(w)$. Checking covariance on pure tensors
and using additivity proves surjectivity.

This equivalence and the residual multiplicity bound give finite
dimensionality on the Levi. The dimension of each occurrence is the
indicator of residual genericity. `InducedWhittaker.heredity` unpacks
the hypotheses bundled in `InducedWhittaker.Cells` and applies
`bruhatHeredity`: the $(U,\chi)$-functionals on the normalized induction
are linearly equivalent to the functionals on the Levi for the Levi
datum. For a parabolic meeting the other component,
`InducedWhittaker.fullDim` applies it on the full group, so each
occurrence has the same dimension, one or zero, as on the Levi.

For a parabolic inside the identity subgroup, `twoPieceInduction` gives
an inclusion by zero extension and a translate whose sum map is
bijective. Since the translating involution preserves the character,
`GenericIntertwining.Component.equiv` identifies the full Whittaker space
with the product of two copies of the space for one piece; this is
`InducedWhittaker.pieces`. In `InducedWhittaker.innerDim`, heredity on
the identity subgroup identifies each copy with the Levi space. Hence
the full dimension is twice the indicator.

`inducedWhittaker` chooses a preimage of each class under the occurrence
map to obtain the individual bounds. It separately sums the indicators
over all occurrences. The two distinct generic indices each contribute
one in the first case. The unique generic index contributes two in the
second case.
