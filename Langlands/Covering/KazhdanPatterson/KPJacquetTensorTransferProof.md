# Jacquet transfer to a standard Levi

`kpJacquetTensorTransfer` proves `KPJacquetTensorTransferStatement` for every
nonempty block shape. The result draws on J. Zou, *Local metaplectic
correspondence and applications*, Math. Z. 305 (2023), article 43,
Remark 3.3, Proposition 3.4 and Proposition 3.10 (2), pp. 10–16.

The proof applies `kpJacquetTensorTransfer_of_star` to three character
identities and detection results. Write `J` and `Jt` for the normalized
linear and covered Jacquet modules. All evaluations below use tuples of
block stars whose projected block powers are regular semisimple.

* `kpJacquetStarFormula` gives zero for the character of `Jt` when `J`
  vanishes. Given a decomposition of `J` as an external tensor of
  irreducibles, it gives the product of the linear root traces divided by
  the ambient lift constant.
* `kpCoveredLeviStarDetection` detects a nonzero `Jt` by a nonzero
  character value. The reduction supplies finite length from irreducibility
  of the original covered representation. Thus vanishing of `J` forces
  vanishing of `Jt`. For essentially square-integrable linear factors,
  scalar cancellation forces each scalar character to kill the group of
  \(n\)-th roots of unity whenever `Jt` is nonzero. Conversely, under this
  scalar condition elliptic separation gives a nonzero root trace in each
  block, hence a nonzero value of the product.
* `kpTensorStarTrace` expresses the character of a given genuine
  metaplectic tensor product up to a nonzero scalar as a product of block
  characters. The given block lifts turn these values into root traces.
  The tensor realization ensures nonvanishing, so one can fix all but
  one coordinate at a tuple with nonzero product. The resulting
  proportionality of root traces and elliptic separation identify each
  block lift up to equivalence with the corresponding linear factor.
