# Interchanging auxiliary places in the product trace

Flicker and Kazhdan, *Metaplectic correspondence* (1986), §28, pp. 105–106,
use the third distinguished place to determine the missing components after
applying pseudo-coefficients. The following sufficient condition keeps the
first place fixed. This matters when only the first place is known to be
supercuspidal.

## The condition

In `HasKPFixedCentreAuxiliaryTrace` write `a,b` for the two auxiliary places
and `d` for the third. Given any finite set of places, one must be able to
choose a finite set `T` of free places containing `d` and all of the given set
apart from `a,b`, and omitting `a,b`. At these free places choose ordinary
local components and covered representations satisfying `IsKPCharacterLift`
for the topology identified with the adelic factor. At `d` the chosen ordinary
component must be essentially square-integrable. The covered targets are
admissible, and the lift condition supplies irreducibility.

Require the [normalized product identity](KPFixedCentreTraceExtraction.md)
with these targets, for some Haar measures on the local groups. All summands
and all competitors belong to the same full central character `Ω` and the
same genuine discrete spectrum for `ε`. Impose the following two conditions.

* Each summand is elliptic at `a` and lifts to the given cuspidal realization
  outside `T ∪ {b}`. In particular it lifts at `a`. No condition on its
  component at `b` is used.
* The closed span contains every competitor elliptic at both `a,b` that
  lifts outside `T ∪ {a,b}`.

These are hypotheses on what the auxiliary tests and the trace comparison
supply. In particular an identity with unspecified scale or without the
competitor condition would need further argument.

## Proofs

`HasKPFixedCentreAuxiliaryTrace.away` applies product trace extraction to
obtain a single subspace `X`. The local isotypy it gives on `T`, combined
with the chosen character lifts, gives lifting on `T` and ellipticity at
`d`. The conditions on each summand then give lifting at every place other
than possibly `b` and ellipticity at `a`. The span condition gives equality
with `X` for any competitor elliptic at `a,b` lifting outside the original
finite set.

`HasKPFixedCentreAuxiliaryTrace.globalLift` uses this result with the empty
set and then interchanges `b` and `d`, taking `{b}` as the exceptional set.
Since `X` is elliptic at `a,d` and lifts away from `b`, it must equal the
second subspace. Thus it is elliptic at `b` and lifts there as `b ≠ d`.
Finally, given a competitor elliptic at `a,b` lifting at almost all finite
places, take the finite set where it fails to lift. Apply the first comparison
again with this set. Both the competitor and `X` equal the resulting
subspace. This proves the full existence and uniqueness conclusion conditional
on the two systems of trace identities. It does not derive either system
from (20.1).
