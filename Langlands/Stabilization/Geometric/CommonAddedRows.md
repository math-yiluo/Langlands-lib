# Transporting an added transfer row to a product position

In the sum (8.1) of Arthur, *A stable trace formula I*, §8, p. 105,
the transfer factors multiply ordinary weighted orbital integrals. This
module derives a comparison of the transfer factors on tests from one
reference transfer row and transport of test pairs. The ordinary integrals
are compared separately.

`ReferenceRow` at a presentation uses a bijection from the classes of the
splitting model to bounded classes on a source Levi. On specified pairs of
added tests, the form at the projected added index of the presentation must
equal the sum of source orbitals against the model transfer vector.
`of_sum` accepts the finite sum with coefficients reindexed by the bijection,
as in `AddedRow` on inserted pairs. `direct` uses equal tests on the two
sides when the indexed transfer row is that reindexed vector.

`added_of_tensors` considers a source image of the form $y k$ with original
index $y$ and added index $k$ over the unipotent part. An original test
$f$ and the product test $f\otimes g$ have representatives $u$ and
$u\otimes v$ at the chosen presentation. `restrict_product` recovers $y$.
The two representation equalities and the product laws show that the
added evaluations at $g$ and $v$ agree after multiplication by the original
evaluation at $f$. Nonvanishing at $f$ permits cancellation.

Given common pullbacks, `SameValue` requires equality of the lifted tests
under the form at the particular projected added index of the common
presentation. This index belongs to the bounded extended endoscopic index
type. Both tensor changes preserve that evaluation. `RowTests` supplies
measured orbitals on the new source Levi, a class bijection and a spanning
family in the finite Hecke space. For every original source test it gives
one original representative. For each generator it then requires a
reference pair and a new added test giving the enlarged representation.
The source tests have the same orbital values under the bijection and the
presentation tests satisfy `SameValue`.

`RowTests.measures` chooses $f$ nonzero under the form at $y$ for each
product expression of the image. Cancellation and the common pullbacks
reduce the evaluation to the reference pair. Substitution of the orbital
values into the finite linear combination proves `MeasuresImage` for the
composite bijection. At a product position, toral images preserve the
unipotent part for a proper datum, and the distinguished case uses the
identity image. With the ordinary integral comparison for that same
bijection, `measured_of_tests` gives `ProductData.Measured`.
