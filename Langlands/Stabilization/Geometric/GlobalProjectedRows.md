# Local measurements on global Weyl blocks

Arthur's change of summation in *On the transfer of distributions: weighted orbital integrals*, proof of
Lemma 9.2, (9.14), pp. 91–94, groups extensions into global classes.
At an extra place in the unipotent argument of *A stable trace formula III*, Lemma 2.1 and §9,
pp. 128–131, a comparison must also keep the parameters of *A stable trace formula I*, §8,
(8.1)–(8.2), pp. 104–106. This module combines the positions and spanning
tests of `GlobalWeylBlocks` with the product and flag projections in
`MeasuredPositionRows` and `ArithmeticFlagProjection`.

Fix the common pullbacks. For each visible reference label, `LocalRow`
uses one element of the unramified splitting model. It asks for the finite
profile equalities between extensions and their selected representatives,
the measured image and ordinary orbital equality at each transported product
label, and the arithmetic test at each flag over the selected representatives.
`FlagTest` reads the projected coordinate of the actual stable label. The
lemma `flagTest_of_extra` also allows a proposed coordinate identified by
the spanning comparisons of `AddedCoordinateTests`. `LocalRows` adds the
normalization of the extension coefficients by the indicated Levi weights.

`LocalRows.measurements` assumes a singleton enlargement. It chooses the
model element separately for each visible reference label. At each product
position `measures_product` then supplies a bijection on bounded classes,
a measured transfer and equality of ordinary integrals for that same
bijection. At each flag the proof applies `arithmetic_selected` to the
transported label. The first component of the flag parameter is the unique
label of the Weyl family. This constructs the `Measurements` used by
`GlobalWeylTests`.

`IdentityFamily.ProjectedTests` requires these local comparisons for each
class and common pullbacks admitting `Tests` on a spanning family, for
cofinitely many places of each identity case and every indicated choice of
readiness proofs. It retains the comparison, normalization and fibre
hypotheses. `weyl_of_projected` uses `Pullbacks.span` and the preceding
construction with the equality of original place sets. The proof supplies
the Weyl tests from these inputs. It does not construct the local models or
the spanning family.
