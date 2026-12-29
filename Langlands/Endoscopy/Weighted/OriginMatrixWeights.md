# Detecting chart coordinates with Chevalley matrices

This module gives two criteria used to construct the root elements of
`OriginIwasawa`. For a chart `C` from Weyl words, `Chart.SignedModel.nonempty`
provides a Chevalley model over the separable closure and signs
$\epsilon_a\in\{1,-1\}$. In its Lie matrix representation the raw vector for
$a$ is $\epsilon_a E_a^{(1)}$, where $E_a^{(j)}$ is the integral divided power
of the root operator, specialized to the field.

The construction starts with the integral simple root operators supplied by
`nonempty_simpleRootData` in `ChevalleyLieExistence`. The module
`ChevalleyLieConstruction` extends them to all roots.
The root obtained by applying the word to its starting simple root agrees
with the label of the raw vector, since the vector is nonzero and lies in
both weight spaces. The word operator and the chosen root operator for that
label agree up to the powers of a sign by `IsRootOp.exists_eq_pow_smul`.
Applying `lieMat_word_rootVector` at degree one gives the required equality.

The map `SignedModel.mat` undoes the conjugation of the chart before
taking Lie matrices. It is injective and respects brackets. Its expansion
from `Chart.modelMap_expand` has a diagonal toral term and one signed root
matrix for each root. The entry at row $i$ and column $j$ of a root matrix
can be nonzero only when the row weight equals the column weight plus the
root. This separates different roots from one another and from the diagonal.
Consequently `diag` reads the toral coordinate evaluated on a model weight,
and `extract` reads $\epsilon_a$ times the root coordinate by the integral
linear form `ChevalleyData.integralRootCoord` of `IntegralRetraction`.
The first divided power is nonzero modulo every prime, so its entries have
greatest common divisor one. The form uses Bézout coefficients on the
nonzero entries. This avoids inverting any particular matrix entry.

* `weight_iff` identifies `C.HasWeight χ` with the matrix support condition
  of weight $\chi$. For the converse, the diagonal detects vanishing of the
  entire toral term because the model weights span the character lattice.
  The root linear forms detect vanishing on every other root.
* `bound_iff` identifies `C.splitBound 0 d` for any rational depth $d$ with
  the lower bound $d$ on the valuation of every matrix entry. The forward
  direction uses `entry_bound` for the Chevalley realization at the origin.
  In the converse direction the same spanning argument works for valuation
  bounds, and the root linear forms have integral coefficients. The signs
  have valuation zero, so extracting the coordinates loses no depth.
