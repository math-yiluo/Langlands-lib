# Global realization of selected auxiliary lines

This is a rank-one construction for the finite and archimedean requirements in Mok, *Endoscopic classification of representations of quasi-split unitary groups*, Proposition 8.3.1(ii), p. 237. Work over a totally real number field with a totally complex quadratic extension and compact additive adele quotient upstairs. Give each parent a positive degree and a sign of square one. Use any `Late.Places` with bound the sum of those degrees, so the choice of primes can be shared with other parts of the construction.

`LateCMSelectedStatement` first fixes a `Late.CMFamilyAt` at each auxiliary prime, including the slots of higher-degree parents. Then choose a finite list of slots, for example the unique slots of the rank-one parents. Also prescribe characters above a disjoint finite set $T$ of nonsplit places, which may be just the distinguished place. The choice of auxiliary families is independent of the list and of those prescriptions.

* If every selected sign is positive and each prescription restricts trivially to the lower completion, the realization has trivial restriction to the lower idele classes.
* For arbitrary signs, supply lower Hecke characters trivial on norms, unramified outside the union, agreeing with the prescriptions on the lower fields at $T$, and taking value one at even valuations and the corresponding sign at odd valuations at the auxiliary places. Also supply infinite characters upstairs whose restrictions agree with those of the lower characters.

In either case `Late.CMRealizes` gives pairwise distinct fixed cuspidal lines with conjugate-inverse Hecke characters, the indicated lower restrictions, the specified finite components on both sets and no other finite ramification. At each complex place the radial exponents vanish. Given any natural bound and an ordering by distinct natural numbers at each place, the weights and their successive gaps exceed that bound.

The construction joins two disjoint finite prescriptions in `LateCMSystemStatement` using the base restriction formula of `LateCMFamilyStatement`. Only the selected lines are globalized. The statement leaves higher-degree cuspidal lifts and the existence of compatible data for negative signs open.
