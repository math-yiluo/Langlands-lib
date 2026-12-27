# Recovering proper inducing weights from subspaces of tests

Arthur, *A stable trace formula I*, §3, pp. 45–46, (3.11)–(3.12),
uses the Weyl-weighted measure from the inducing axes and a sum over
occurrences for the coefficient. The distributional reformulation of
Proposition 10.7 in §10, pp. 144–146, motivates the converse question
addressed here. How much testing suffices to recover continuous weights
on the ordinary proper inducing axes? This is a derived criterion in
the setting of `UnitaryExpansion` at a fixed level and radius.

## Assumptions on the tests

Use a family of `LevelCompression` data for the ordinary integrated
action, with its given measures, common finite-dimensional ranges at
each label for each test subspace, and simultaneous realization of
products and adjoints. `MatrixIdentification` requires the following.

* On the image of the regular proper parameters `E.label`, each
  restriction of positive dimension is onto the full endomorphism
  space. Within each family member these restrictions have distinct
  kernels for distinct labels of positive dimension.
* Every label in that image has positive dimension for some member.
  For each member there is a dimension bound almost everywhere for
  `E.properμ`. The bounds may vary with the member.
* On the chosen subspaces the ordinary transforms are measurable.
  Their induced values, including constituent multiplicities, are
  continuous on each proper relative twist axis.

For uniqueness and the ensuing comparison assume additionally that
the ambient unitary label space is standard Borel. On the good
parameters the induced value is the single branch trace, giving
continuity of the pullback. Take the measurable conull carrier in
the image from `RegularParameters`. Fullness in positive dimension
produces a test with nonzero trace. `MatrixCompression.localData`
and `MatrixTests.unique_of_cover` now imply equality almost everywhere
of two coefficients if their products with all the chosen traces are
integrable and have equal integrals.

## Comparison and extension

Let $A$ be continuous inducing weights, regular in the sense of
`ContinuousInduction.Regular` on every proper axis. Assume the
integrability and norm summability of `AbsoluteBranches` for each
chosen test. By `integrate_branches`, equality of the tested branch
sums with `E.induced` then compares the full occurrence coefficient
of $A$ with the ordinary coefficient almost everywhere for the proper
measure. This measure omits the ambient inducing Levi. Its remaining
Weyl factors are positive, so equality holds for each proper induced
measure. Pull back to each discrete label's axis. Generic Weyl
cancellation on both sides gives equality of the weights almost
everywhere there. Continuity of the ordinary weight on this axis,
together with continuity for $A$ and full support of Haar measure,
gives equality everywhere.

With that continuity on all proper axes, `tested_iff` makes the tested
identity equivalent to equality of all proper weights. The reverse
implication integrates the equal weights with the original Weyl
factors. `absolute_of_weights` pulls back the integrable ordinary
density on each branch and uses integrability for the sum of their
pushforwards to obtain absolute convergence for every test.

`recover` also gives the tested identity for every level test and
the pointwise identity `A.proper = E.difference`. For the latter,
`proper_of_weights` replaces each proper occurrence individually.
At discrete labels `finite_at_disc` permits splitting the sum into
the diagonal and its complement. Elsewhere there is no diagonal
occurrence. This argument preserves exceptional constituents and
requires no comparison of the ambient weights.

The criterion leaves the construction of the test subspaces, the
regularity hypotheses and the original tested identities open.
Identifying transferred endoscopic terms with such a family of
branch sums is a separate requirement.
