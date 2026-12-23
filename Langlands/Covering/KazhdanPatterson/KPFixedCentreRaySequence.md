# Elliptic traces in a fixed central sector

`HasAtMostOneCompetitor` asks that two members of the indicated family
coincide if both are weak lifts with the given central action and both
have elliptic components at $a$ and $b$. A weak lift matches at cofinitely
many finite places. Ellipticity here requires an essentially square-integrable
ordinary witness. A nonzero star value alone does not supply that witness.

The following consequences of the orbital product identities are internal
to the finite-place comparison. They use fixed-centre targets and local
models of the members of a sector expansion.

* `HasOrbitalProducts.at_test` fixes any test at one place supported on
  the elliptic power locus with nonzero target trace. Insert it in the
  orbital product and use `HasKPWeightedTraceProduct.detect_insert`.
  The resulting detection property for the remaining tests permits
  `HasKPTypeTests.avoid` to exclude the incorrect types of any prescribed
  finite list of indices. The selected member still has nonzero trace on
  the fixed test, hence a nonzero elliptic star value. It lifts outside
  the product set and wherever its type occurs on the list away from
  the fixed test place.
* `HasSectorOrbitalProducts.ray_or_sequence` assumes the competitor bound
  in this expansion and auxiliary discrete series at $a,w$ with $a\ne w$.
  For every sufficiently large finite set $Z$, take the product set
  $Z\setminus\{a\}$ and fix the test at $w$. The selected members lift at
  $a$ and are therefore elliptic there. Among these members at most one
  is elliptic at $b$. Apply `kpTraceRay_or_typeSequence` with that property
  and with equivalence of local models as equality of types.

The first alternative gives a member elliptic at $b$ matching off $w$.
Its trace on elliptic power tests at $w$ is a nonzero multiple of the
nonzero restricted target trace. The second gives one such test detecting
the target and every member of a sequence nonelliptic at $b$, with the
same set of mismatches contained in $Z\setminus\{a\}$. At every mismatch
other than $w$ the types along the sequence are pairwise inequivalent.
Both alternatives give weak lifts matching at $a$ with a nonzero star
value at $w$. Neither asserts a match at $w$.
