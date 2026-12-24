# Regular tests before outer averaging

`TensorRegularStatement` gives a local input to the comparison in AGIKMS,
arXiv:2410.13504v3, Appendix D.3, pp. 183–184. Keeping the matching predicate
arbitrary and recording three separate compatibilities also permits a
source family indexed by occurrences in induced representations.

Fix a characteristic-zero nonarchimedean local field and additive character,
a finite character family on the source group and two on the target factors.
Assume the topological group and Haar measure hypotheses in the statement,
including regularity and right invariance. Require admissible irreducible
external products for the target. Specify germ models $A,B,B'$ and a tensor
expansion $T$ for the two target models. The local hypotheses are as follows.

* The source regular distributions are orbital integrals as in `Orbital`.
  Require `AtOrbit` for the designated source datum at one index and for
  the specified datum at every regular index in each factor. This includes
  isolation of the point, Whittaker lattices and individual multiplicity
  at most one.
* The two factor actions are continuous and commute with scalars. Each
  factor has `InvariantFiber` for its specified invariant map. Assume
  `Symmetry` for the three specified automorphisms.
* The Weil data for $A,T$ satisfy `Kottwitz` and the designated source
  transfer factor is `normalizedNilpotentFactor` with last argument one.
  A contracting sequence is given with `TransfersTo` for the specified
  matching predicates, for every pair of scaled charts.

Then there exists a `RegularTest` for the given group matching and the
external tensor family on product Haar measure, with product subgroups and
characters indexed by pairs of regular indices. There are linear maps on
Lie algebra tests witnessing `OuterCompatible` for the source automorphism
and separately for each target automorphism extended by the identity.
The result requires no packet character relation.
