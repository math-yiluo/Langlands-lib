# From the two invariant forms to the ordinary geometric recursion

`OrdinaryRecursionStatement` combines the scalar expansions (2.7) and
(2.11) of Arthur, *A stable trace formula I. General expansions*, §2,
pp. 30–35, with transfer as in §5, (5.3)–(5.5), and the construction in
§7, pp. 90–97. It states the construction (7.1)–(7.4) and the geometric
criteria of Lemma 7.2 for a family with the following inputs.

## Inputs and range

* `OrdinaryFamily` fixes the settings, with their groups, central data,
  sets of places, tests and distribution bases. It includes the proper
  transfers and is closed under passing to their auxiliary settings.
  `GeometricSetting.Realized` requires the setting and transfers together
  to come from a single ordinary global setting and its choices of
  auxiliary data. Coefficient independence and the transfer inputs in
  `RealizedTransfer.Inputs` remain hypotheses. In particular this uses the
  given local transfer identities, global choices and weights.
* The Hecke test spaces and local normalizations, bounded preimages
  under auxiliary transfer and preservation of global parts are assumed
  at the corresponding settings. The invariant forms are linear maps on
  the actual test submodules. Each has a discrete scalar expansion there,
  supported in the elliptic case on admissible elliptic indices.
* The orbital form is given everywhere. `large` selects the sets of places
  for the large-set expansion. The elliptic assertion is made at those
  sets containing a finite place, where admissible replacement applies.
  These conditions depend only on the set of places, which remains
  fixed along the auxiliary recursion.

## Conclusions

`Extracts` determines unique invariant coordinates in each semisimple
part. Unused elliptic inputs are set to zero for uniform indexing. The
resulting `CoefficientSystem` has matching transfers and a unique solution,
including the support properties needed for summation. Its lower inputs
are the stable restrictions from the auxiliary settings. Induction goes
to smaller derived dimension or, from a group that is not quasi-split,
to a quasi-split auxiliary group of the same derived dimension. The rank
is twice the derived dimension plus one in the non-quasi-split case.
No coefficient comparison on these smaller groups is assumed here.

`Criteria` gives the expansions, including finiteness on each test, and
identifies the invariant expansion with the original form on its domain.
Equality of endoscopic and invariant coordinates on the extended invariant
indices is equivalent to equality with that form. In the quasi-split case,
vanishing of the residual coordinates outside the stable basis is equivalent
to stability of the residual form. Both assertions are restricted to allowed
parts. For the elliptic form these are the admissible parts. For the orbital
form the extended domains come from the supplied Levi systems, subject to
invariant generation, restriction laws and compatibility of induction
with transfer to each smaller setting. The statement does not assume the
stability or equality in either criterion.
