# Returning the identity part from a finite place

This is an internal form of the change of places for the
unipotent coefficient comparison in J. Arthur, *A stable trace
formula III. Proof of the main theorems*, §9, pp. 128–131.
It uses the ordinary and endoscopic products in *A stable trace
formula I. General expansions*, §§2 and 8, and the Levi
rearrangement of §10, pp. 139–140. The construction
retains the enlarged set \(V\cup\{q\}\) for all proper auxiliary
groups.

`StableLevel.IdentityInputs` starts with selected identity parts
and their support laws. It asks for support of the enlarged
elliptic coefficients, product laws on those parts, ordinary test
expansions, stability inputs in the quasi-split case, and Hecke
trace realizations at the enlarged level. `occurrences` applies
the raw return and test return statements to get each unipotent
row. The coordinate calculation of `UnipotentIdentityContraction`
then writes the original elliptic vector as a sum over extended
product occurrences. This calculation uses no elliptic projection
on the other parts. `sources` uses the trace comparison at the
finite place for the enlarged group and its proper Levis to prove
the stable source assertions for these occurrences.

`IdentityReturn` fixes a new finite place and a family covering
the original identity parts. Its closure condition provides
levels on the proper auxiliaries and transport once the stable
source assertions hold. `vector_eq` inducts on an upper bound
for the group rank used in coefficient recursion. Each proper
auxiliary has smaller rank and is quasi-split, so its residual
equals its stable vector by induction. Substitute these
identities in the flag sum. The Levi rearrangement and single
unramified integral statements give the counts and integral law
for transport. The equality of the two finite sums identifies
the original elliptic vector with the proper sum plus the
distinguished contribution.

`unipotentComparison` evaluates the last identity on the tests
in the residual criterion. The distinguished contribution
vanishes there by the stability inputs and stable source
conclusions. The stable span assumption in the quasi-split case
then gives the coefficient comparison. The existence of a family
with the listed analytic and transport properties remains an
input, as do the stated comparison and return theorems.
