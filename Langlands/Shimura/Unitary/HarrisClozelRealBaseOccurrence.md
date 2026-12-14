# Twisted local factors of the regrouped division action

`RealBaseAction D H` consists of a strongly continuous inner-product-preserving
adelic action of the division group over the totally real field $E$ on $H$,
irreducible for closed invariant subspaces, together with a bijective bounded
linear operator implementing `divisionRealBaseTwist D`. For the local results
$H$ is complete. `R.OccursAt w ρ` means that $\rho$ has a nonzero equivariant
linear map to this space for the inclusion of the CM place $w$ followed by
adelic regrouping. The two results take such an occurrence of an irreducible
admissible representation as input.

## Origin and proof

These are applications of `HarrisClozelTwistedOccurrence` to the local
inclusions of `HarrisClozelRealBaseInclusion`. The global covariance identity
restricts to the local one by `divisionRealBaseTwist_ofPlace`.

* `RealBaseAction.nonsplit` pulls back the component at the unique place
  above $v$ through `divisionRealBaseNonsplitChart`. The inverse chart is the
  one-place inclusion. Thus `ofPlace_divisionRealBaseInclusion` transports
  the given occurrence. The adelic splitting at $v$ and
  `exists_twistedOccurrence` give an invertible local intertwiner.
* `RealBaseAction.split` uses a topological group chart $b$ of the chosen
  factor at $w$ with target $B$ satisfying the local hypotheses of
  `twistedOccurrence_exchangeRep`. The representation on $B$ pulls back by
  $b$ to the given component. The first coordinate inclusion agrees with
  insertion at $w$ after $b^{-1}$ and regrouping. Transporting the adelic
  splitting at $w$ therefore supplies the commuting factor required for
  `twistedOccurrence_exchangeRep`. The twist swaps the two coordinates by
  `divisionRealBaseSplitChart_twist`, giving the external square with the
  permutation intertwiner. This argument uses no occurrence hypothesis at
  the conjugate place.
