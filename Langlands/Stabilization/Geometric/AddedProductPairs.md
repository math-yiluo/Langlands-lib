# Added test pairs at product positions

Arthur, *A stable trace formula I*, §8, (8.1), p. 105, uses transfer
on the added places. The following is an internal way to verify the
measured transfer identity there using the test spaces of two products.

`Presentation.AddedPairs` fixes measurements on the source and relates
source tests to tests on the group of a stable presentation. The first
projection must cover every finite Hecke test under the given inclusion.
For each expression of the specified image as `some (productE y k)`,
the evaluation at `k` on the first test must equal the evaluation at the
presentation's added index on the second. An absent image imposes no
condition on these values.

* `diagonalPairs` uses equal tests. Injectivity of `productE` applied to
  the projection identity identifies the added index.
* For a proper datum `inserted_covers` projects the submodule of inserted
  pairs to the source test space and then to the ambient space. At the
  added places the archimedean places have been excluded and the source
  levels are good. Hence `insertedHecke_eq` reduces the inclusion of the
  finite Hecke space to its generators. Each generator lies in the image
  by `finiteLift`. Taking a preimage and using subtype extensionality
  gives the desired partner.
* `Realizes.properPairs` uses this relation under the hypotheses of
  `restrict_image`, including local transfer, surjectivity of the source
  map, product rows, Hecke inclusions, independence, toral images,
  coverage and stable tensor compatibility. A product expression makes
  the image present, so the evaluation identity follows by restricting
  that image to the added places.

`Common.MovesPairs` asks for each pair at the new position to lift to
a pair in a reference row. Source orbital values must agree under a
class equivalence, and the two auxiliary tests must give the same value
after pullback to the common presentation. `measures_of_pairs` takes the
entire finite Hecke space as its spanning set. It chooses a partner and
a lift for each test, uses `sameValue_iff` to compare the auxiliary
evaluations, and applies the reference transfer law. Replacing each
orbital value in the resulting finite sum gives `MeasuresImage` for
the composite class equivalence.
