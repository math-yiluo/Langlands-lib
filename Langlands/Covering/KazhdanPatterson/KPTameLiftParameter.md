# Tame lift parameters on the discrete spectrum

Let \(C\) be a KP trace cover of rank \(r+1\) and degree \(n\), with
determinant twist \(c\). At a tame finite place \(v\), use the normalized
integral splitting `C.tameSplit` and a Haar measure on the twisted cover.
The function `tameModelParameter` assigns to an admissible representation
with a one-dimensional fixed space the parameter `kpCoverStandardParameter`
in the coordinates of the finite completion. The definition
`HasTameLiftParameter` relates a cuspidal realization \(S\) to a parameter
\(u\) if such a model with parameter \(u\) admits a KP character lift to a
linear local component of \(S\). The component is pulled back along the
specified comparison of completions. The definition makes no reference to
an automorphic subspace on the covering side.

Assume
\[
  \gcd(n,(r+1)(1+2c)-1)=1
\]
and use a uniformizer with `HasKPStandardGenerators`. For the automorphic
quotient with a finite right invariant measure, let \(X\) be a genuine
discrete irreducible subspace with a nonzero vector fixed by the lifted
integral subgroup at \(v\).

* `tameParameter_eq_iff` identifies the genuine irreducible admissible
  models with a fixed line that act isotypically on \(X\). These are
  precisely the ones with parameter `C.tameParameter` of \(X\).
* `globalLift_iff_hasTameLiftParameter` expresses
  `IsKPFinitePlaceGlobalLift` to \(S\) as `HasTameLiftParameter` at this
  parameter of \(X\).
* `tameTraceWeight_lift_iff` applies the equivalence outside a finite set
  containing the non-tame finite places. Let \(B\) be a set of irreducible
  subrepresentations and \(T\) a continuous linear operator with genuine
  range fixed by all the indicated integral subgroups. Wherever
  `kpDiscreteTraceWeight B T` is nonzero, membership in \(B\), genuine
  discreteness and simultaneous lifting to \(S\) are together equivalent
  to the family of local parameter conditions.

## Proof

For an isotypic realization, `kpLocalSphericalParameter_eq` computes the
parameter from the spherical corner action on the nonzero fixed space.
For the converse, `exists_tameTraceModel` supplies an irreducible
isotypic realization. Its fixed space is nonzero by the action of the
corner unit, hence is a line. The realization is genuine by
`kpTraceIsotypic`. The diagonal cocycle identity and the rank and twist
condition allow `equiv_of_kpCoverStandardParameter` to identify this
model with the proposed one. Precomposition by the inverse equivalence
transports the isotypic relation.

A finite-place lift may use other splitting data. The two homeomorphisms
from the adelic factor induce the same topology, so `IsKPCharacterLift.change_split`
transports the character identity. The fixed space of the lift witness is
nonzero by isotypy and is a line by `kpTameSphericalFixedLine`. This gives
the forward implication. In the reverse direction, recover isotypy from
the parameter and use the normalized splitting itself in the lift.

Finally `kpDiscreteTraceWeight_support` gives membership and genuine
discreteness. `kpDiscreteTraceWeight_fixed` supplies one nonzero vector
fixed at every required place. Apply the single-place equivalence to
each of these places.

This reduction leaves open which parameters admit a character lift to
the given linear component. In particular it does not identify that set
with the singleton consisting of the linear Satake parameter.
