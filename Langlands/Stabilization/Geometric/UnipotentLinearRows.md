# Linear tests on an enlarged stable fibre

In the restriction and transfer comparison of Arthur, *A stable trace
formula I*, §4, p. 64 and §10, pp. 139–140, an original test has to
serve several stable evaluations. The construction here gives compatible
choices of original tests as the input varies. The regular evaluations
use the convention of §1, pp. 17–21.

`Enlargement.LinearRows` assigns a `TestFamily` to every input. Each
label has one presentation and a complex linear map into its test space.
The extra indices at which the family represents a projected evaluation
even when the enlarged image is absent are fixed. The equality with the
set for the zero input records this independence.

* `directRows` uses the input itself and allows all extra indices.
* `RealizedTransfer.Level.Realizes.properRows` chooses a linear section
  of the original matching relation by `linear_match`. It uses the same
  section at every stable index in `properFamily`. The extra condition
  is the implication from presence of the original image to visibility
  at the added places. Its two terms are determined by the label.
  `properRows_of_row` verifies membership if an added transfer row for
  the label has nonzero coefficient vector.

The proper construction uses realized compatible levels, local transfer,
surjectivity on original source tests, product rows, coverage, stability
on target tensors, the toral image and dimension hypotheses, and the
stated Hecke inclusions and independence. The nonzero vector is a
sufficient condition supplied separately.

`ProductData.applyRows` restricts to a Levi and then applies these rows.
`applyRows_linear` identifies the restricted test with the value of the
linear restriction, composes the linear maps and moves the result along
the equality of place sets. `rowPresentations` takes the presentations
at zero. `applyRows_data` proves these work for every input by constancy
of the presentation in a linear family. `applyRows_extra` transports
the fixed set of extra indices through the restriction.
