# Local weighted transfer on stable Lie germs

MW VII.5.9, pp. 831–832, compares direct transfer followed by descent
with a sum of transfers of descended tests. The constants in this sum
come from VII.5.7, p. 826. `CoveringOrbitalStatement` is a conditional
form of the local calculation in the regular row coordinates of
`NonstandardProductTransfer`.

At each place a `Diagram` relates two matching problems with the same
auxiliary source. One has the second Lie algebra as target. The other
uses the `Matching.SumData` of `CompositeRows` with first Lie algebra
target. Its stages include existence of matches for each of two
successive local transfers per branch. A bijection identifies the
branches with the chosen representatives.

* `Expansion` gives the transfer factor laws, vanishing of the
  perturbations, orbital descent, control of the arguments and the
  coefficient expansions of `CoveringExpansion`. The branch scalar is
  the inverse component index times the transfer constant.
* `Covers` identifies the two measured rows eventually in a common
  filter. Any set of this filter maps onto all rows at sufficiently
  small values of the common parameter.
* `TestsMatch` identifies the stable germ of each composite match on
  a descended test with its branch image. It requires the second test
  to give the direct transfer rows near zero and the two tests to
  match as nonstandard orbital germs.

Under these hypotheses and the two stated comparison lemmas, one can
choose representatives \(f_y\) of the first-side branch germs for each
local input. On every row at sufficiently small parameter, both designated
orbital evaluations then agree with
\[
  \sum_y n_y^{-1}\delta_y\, SO_{\mathrm{left}}(f_y).
\]
This is `Factors.Orbital`, with the neighborhood allowed to depend
on the place and input. The local geometric existence of the diagrams
and the factor laws is outside this calculation.
