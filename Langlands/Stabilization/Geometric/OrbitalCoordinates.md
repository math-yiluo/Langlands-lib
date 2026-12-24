# Orbital coordinates for the global epsilon representatives

This module assembles the local ingredients for the representatives in
Arthur, *A stable trace formula III*, pp. 39–41, (3.11)–(3.14). It applies
to invariant and stable orbital coordinates separately.

An `OrbitalCoordinate` identifies the supplied values on source tests and
on local Levi tests with evaluations on a common orbital quotient. The
source map is a `CuspidalRestriction` into that quotient. The class map
from Levi tests is surjective and pulls the specified cuspidal condition
back into the cuspidal tests. `lift` chooses a representative of one class
and proves both the value identity and the cuspidality implication.

* `ofRestriction` uses the test space presenting the quotient. This
  applies to the constant terms and transfers of `NestedConstantTerms`
  with the designated linear forms on the full quotient.
* `ofCentral` uses a `LeviRealization` and a map to equivariant almost
  compact classes. The forms `centralValues` evaluate the central
  components at the semisimple classes of the local arguments. The
  hypotheses identify these evaluations with the prescribed values even
  at singular arguments, require vanishing on induced arguments for the
  specified source tests and give the cuspidality criterion on Levi tests.
  The intermediate cuspidal subspace is the intersection of the kernels
  at induced arguments.

`EpsilonData.localLiftsOfCoordinates` takes these coordinates at each
place and the factorizations on compact products. It constructs
`EpsilonData.LocalLifts` for the actual height-domain test space by
`HeightDomainProducts.product` and the individual lifts. At the
distinguished place the source cuspidal condition is pulled back to the
chosen local domain $J_v$. In particular this allows the extra unstable
condition for the principal stable datum. The construction retains the
localization map of the given global basis. Concrete choices of the
quotients, the local identities and the compact factorization remain
inputs.
