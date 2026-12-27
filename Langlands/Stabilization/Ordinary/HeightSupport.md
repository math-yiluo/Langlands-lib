# Admissible representatives on the height domain

Module `Langlands.Stabilization.Ordinary.HeightSupport` is in the namespace
`Langlands.Stabilization.Ordinary.HeightRows`. It derives the admissible-support
part of geometric transfer from a geometric separation condition. It combines
the representative formula of `HeightTransfer` with the finiteness theorem
`Geometric.admissiblePolynomialCut`. The bounds follow the argument of
`Geometric.AdmissibleReplacementProof`. Here the preserved data are the
orbital equations at relevant rows.

## Separation of one obstruction

Fix transfer data `D` for `T`, places `V`, target tests `U` and a subset `X`
of the source points. A `Cut D U X` is a complex function on the auxiliary
points with three properties.

* Multiplication after restriction to the height domain preserves `U.space`.
* For each relevant row, on every conjugate of every rational representative
  in the target stable sum, the weight has its value at the target tuple of
  the row.
* If a conjugate of any of the source representatives of a relevant row
  lies in `X`, the weight at its target tuple is one.

`Cut.apply` multiplies a geometric target test by this function. The support
of the product lies in that of the original test by monotonicity of closure
(`Cut.support`). The condition `Cut.Avoids p` excludes the localization of
a polynomial `p` from the Weyl tuples on the closure of the nonzero locus of
the restricted weight. Thus it excludes this tuple from the support of every
product test (`Cut.avoids_support`). The constant one and products are cuts
(`Cut.identity`, `Cut.product`). A product avoids every polynomial avoided by
either factor (`Cut.avoids_product`). By induction, cuts avoiding individual
members of a finite set yield a cut avoiding the whole set (`Cut.finite`).

`Separates D Ts U` is the additional geometric hypothesis. For `X` the support
of any admissible source test, each of the following polynomials can be avoided
by some `Cut D U X`.

* The zero polynomial.
* A global polynomial integral outside `V` whose trailing coefficient fails
  to be a unit outside `V`.

This condition concerns incidence of orbits with source supports and the
availability of multipliers. It involves no choice of a transfer or a stable
class of functions. Its verification for a particular group and levels is
separate from the conditional results here.

Under `WeylRegularity` on the auxiliary side, `separates_of_clopen` gives a
sufficient criterion. For each source support and polynomial as above, find
one place in `V` admitting `WeylCutoffs` on the target where the local Weyl
coefficients are constant on the indicated stable representatives and their
conjugates. A clopen set of coefficient sequences must contain the sequences
of all relevant rows meeting the source support and omit the sequence of the
polynomial at this place. Use the indicator of the inverse image as the
multiplier. The cutoff hypothesis puts the product in the test space.
Continuity makes the inverse image closed on the height domain, so its
complement excludes the unwanted fibre even after taking support closures.

## Preservation of the representative formula

`Cut.stable` pulls the common scalar out of each integral in a target stable
sum, then out of the sum and past the discriminant. Extension by zero respects
the multiplication both on and off the height domain. For `X` the source
support, `Cut.orbital` therefore preserves `OrbitalEquations`. Indeed, at a
row where the multiplier differs from one, all conjugates occurring in the
source integrals miss `X`. Every integrand vanishes by extension by zero
and the definition of support. The orbital sum at that row is consequently
zero. At the other rows multiplication leaves the stable value unchanged.

`admissible_equations` requires `Separates`, auxiliary `WeylRegularity`,
compactness of target supports modulo the central torus, and a finite place
in `V`. Given an admissible source test and a target test supported on the
designated tuple satisfying the orbital equations, it gives a target test
with these same properties and admissible support.

For this proof, each coefficient vector on the target support is bounded by
the continuous image of a compact subset of the height domain because Weyl
coefficients are invariant under the torus. At the chosen finite place a
uniform degree bound follows from the characteristic polynomial degree and
finiteness of the local components. The first assertion of
`admissiblePolynomialCut` now gives only finitely many global polynomials
integral outside `V` occurring in these bounds on the support. Select those
whose trailing coefficient violates the unit condition and add zero.
Multiply by a cut avoiding this finite set. Its support shrinks, so every
obstruction on the new support would have belonged to the removed set.
Vanishing off the designated tuple and the orbital equations persist.

## Application to geometric transfer

For `A : RealizedTransfer Db c`, `admissibleLift` uses the following data in
addition to the separation, compactness, regularity and finite-place conditions.

* `A.data.Hypotheses` supplies local transfer and determination at the joint
  infinite block and every finite block, and unit transfer outside the
  exceptional set. `A.good` puts every exceptional place in `V`.
* The source restriction is surjective and every geometric target test
  supported on the designated tuple lies in the target range. The restrictions
  evaluate as `sourceRealize` and `targetRealize`. The rows of `A` are `relevant`.
* The row formulas, `ImageCompatible` and σ-finite quotient measures on both
  sides give `equations_of_transfer`.

Lift the admissible source test and use `A.data.existsAt` at `V`. Apply
`admissible_equations` to the resulting realized transfer, then lift the
new target test. The target row formula identifies the rows of the new lift
with those of the original finite transfer on `relevant`. Applying the target
part of `A.compatible` to their difference proves equality in the stable
quotient. By `pull_match` this gives the admissible representative required
by `A.AdmissibleLift`. The new representative need only give the same stable
class as a finite transfer.

`hasTransfer_of_separates` combines the admissible lift with ordinary existence
using `HeightRows.hasTransfer`, with the dimension and principal-datum inputs
for `A.auxiliary`. Finally `HeckeModel.hasTransfer` specializes to
`HeckeModel.transfer`, retaining its row, detection and normalization hypotheses.
`hecke_compactModTorus` provides the compact support condition. The source and
target `LiftStatement` hypotheses give the required range results by
`HeckeModel.source_surjective` and `HeckeModel.mem_range_target`.
