# Transport at one extra place

In the rearrangement on pp. 139–140 of J. Arthur, *A stable trace formula I.
General expansions*, one compares the expansion indexed by Levi endoscopic
data with that indexed by endoscopic groups and their Levis. The product
label determines the coefficient $b^{\widetilde M'}_{\rm ell}$ and the
value at the original places. The extra-place stable integral also depends
on the extension to an overgroup. This module explains the precise transport
inputs for `IdentityAuxiliaries.Reindexing` when one finite place $q$ is added.

* `StableLeviLabel` records a quasi-split coefficient case at the enlarged
  set, an admissible stable elliptic index, and hence the stable coefficient
  used for the common Levi label.
* `RamifiedIntegral` identifies a transferred integral with the one-place
  model for a ramified datum. `eq_zero` uses
  `UnramifiedLeviSingleStatement` and the vanishing of the endoscopic
  expression in `SingleInputs`. This is the ramified case of the argument
  of STF I, Proposition 8.1.
* `IdentityAuxiliaries.Transport` gives the label and local model data of
  `UnipotentFlagWeights`. For each labelled product and flag it assumes
  identification of the individual coefficient with the common stable
  coefficient and agreement of its evaluations on original-place tests
  with the common function `value`. The product integral is identified with
  the transferred integral and the flag integral with `stableIntegral` on
  the extension label. These individual identifications are the inputs on
  auxiliary transport and compatibility with the chosen normalizations.
  An omitted product must have ramified integral data or zero evaluations.
  An omitted flag must have zero stable integral or zero evaluations.

`matches_orbits` uses these identifications at the chosen representatives
and at each term. Extensionality on tests yields the required equalities in
the distribution space. The ramified calculation handles the omitted
products. `reindexing` combines this with `counts_of_labels` from
`LeviRearrangementStatement` and `integralLaw_of_single`. In the application
the transport data are used once the sources at the enlarged set have been
shown stable. This construction assumes no equality of the two global sums.
