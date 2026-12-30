# Two cuspidal places on the spectral side of the Levi

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.7.2, p. 1230, use cuspidality at two places to replace the spectral side
of the selected Levi by its discrete part. `SpectralInsertion.Statement`
is a sufficient criterion for this step with both places finite. It uses
`SinglePlace.Statement` for the geometry of the relative split spaces.

## The mixed test and local hypotheses

`Infinity.h` is the sum of tensors with the epsilon map at one place and
compact constant terms elsewhere, for finite and infinite places together.
At each of two distinct finite places `CuspidalInsertion.At` requires
relative cuspidality of the original compact test and cuspidality of its
epsilon value on the selected Levi. The latter is expressed on regular
points of proper Levi spaces.

Consider a proper Levi below the selected one. Use the same tensor dual
and local linear forms as in `CuspidalInsertion.Factors`. A form can split
by the diagonal measure coefficients of `SinglePlace.System`, or be an
unweighted product of bottom rows (`Product`). These are identities on
all pure tensors. At each distinguished place `DescentAt` requires two
identifications on the entire local space of allowed tests.

* On compact constant terms a row below the top factors through a constant
  term in the original group along a Levi space containing no conjugate
  of the selected one in the rational chart.
* On epsilon values the bottom row is the Fourier series of the height
  coefficients of a functional in `EpsilonBound.induced`. This is the span
  of functionals factoring through proper constant terms of the selected
  Levi. The Fourier parameter and functional are fixed in this identity.

`rows` takes the complex span of the resulting split forms and then its
closure for pointwise convergence on the mixed tensor space. Thus the
criterion also applies to pointwise limits, with no choice of norm on
the orbital quotients. Every member vanishes at the mixed test.

## Passage to the proper expansion

`Splits` is the input identifying local values in an invariant proper
expansion `T` of the selected Levi. For each label and each constituent
with nonzero projected coefficient, almost everywhere on each parameter
quotient the local value must be an evaluation of a member of `rows` on
the mixed test. The functional can vary with the constituent and
parameter. The measures, normalizing factors and convergent pairings
are those of `LeviCharacter` and `GlobalWeightedCharacter.value` as in
X.4.9 (1), pp. 1200–1201. The conclusion gives zero for each such
integrated character, zero for every ordinary label, summability in the
labels, and `T.invariant = 0` including the relative Weyl weights.

The splitting, descent and character identifications are hypotheses.
This result neither constructs the invariant weighted characters nor
asserts a trace formula or the vanishing of the discrete term.
