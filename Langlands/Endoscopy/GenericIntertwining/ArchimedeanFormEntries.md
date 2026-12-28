# Nonzero Lie algebra entries for classical forms

The `ClassicalEntries` conditions of `ArchimedeanRootCoordinates` follow
from the matrix models in `ArchimedeanFormGradings`. The proof uses the
paired matrix units of `FormLie.paired_mem`. For the permutation $p$,
coefficients $c$ and field involution $\sigma$ of the form, these units are
$$
  a c_j E_{ij} - \sigma(a)c_i E_{p(j),p(i)}.
$$
`Survives F i j` says that $p(j)\ne i$ or that some $a$ makes the two
coefficients unequal. Under `F.Signs`, `Survives.hasEntry` uses $a=1$ in
the first case and the given coefficient in the second.

* `ClassicalEntries.linear` assumes the matrix inclusion on the whole
  general linear group is the identity. The one-parameter exponential
  criterion puts every matrix unit in the Lie algebra.
* `ClassicalEntries.unitary` uses the quasi-split real unitary model. If
  cancellation held for every scalar, the choices $1$ and $\mathrm i$
  would first give equal coefficients and then force $\mathrm i$ to be
  real.
* `ClassicalEntries.of_form` deals with the other three kinds when
  the form permutation sends each position to its reflection or fixes
  it. Entries for distinct first-half indices and those involving the
  odd middle coordinate have distinct companions. In type C the
  hypothesis on opposite positions is verified in
  `ClassicalEntries.symplectic` by the two opposite Gram signs.
* `ClassicalEntries.odd`, `ClassicalEntries.orthogonal` and
  `ClassicalEntries.special` apply the same argument to the odd model
  and the full and special even models. `evenPerm_cases` handles the two
  fixed axes of the nonsplit even model explicitly.

The form models over an `RCLike` field use the specified module topology
and positivity of the star involution. These computations establish
occurrence in the Lie algebra. They do not determine the connected
component of a group element.
