# The proper endoscopic terms on geometric tests

`ProperExpansionStatement` isolates the proper endoscopic contribution
in James Arthur, *A stable trace formula I. General expansions*, §7,
pp. 95–97, (7.5), (7.6) and the proof of Lemma 7.2. The support assumptions
use the same principle as §2, Proposition 2.2, p. 32, applied to the
discrete supports of §7, pp. 92–94.

Fix either the orbital or the elliptic range. `C.lowerTerm` is the product
of a smaller group's stable coefficient and its basis distribution evaluated
on an auxiliary test. `C.lowerForm` sums these products over the stable
indices of that group. In the elliptic case the coefficients are understood
with their zero extension. The intended identification with the stable form
uses the smaller-group expansion and stability as induction hypotheses.

There are two support inputs. `C.LowerDiscrete` requires only finitely many
nonzero stable coordinates over loci meeting a bounded set on each auxiliary
group. `E.BoundedPreimages` requires a bounded set on the auxiliary side
meeting all loci whose images meet a given bounded set. Here bounded sets
are covered by finitely many test supports, as in `GeometricLocalization`.
The latter input concerns the correspondence of semisimple parts and is
independent of all coefficients.

The conclusions are local finiteness of the parts with contributing lower
coefficients and of the weighted proper distributions, finite support of
the smaller-group expansions on each test, and linearity and stability of
the resulting auxiliary forms. For matching tests and the transfer law on
basis distributions, the sum of the proper distributions evaluated on the
original test equals the sum of those auxiliary forms on the matching
tests with the prescribed rational weights. In particular this value is
independent of the matching representatives. No identity-datum term occurs
in this calculation.
