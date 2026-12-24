# Enlargements in a simultaneous coefficient system

`CoefficientSystem.Resolved.PlaceData.family` builds a `PlaceFamily` at
the original $V$ in a fixed solution $X$ of the coefficient recursion of
Arthur, *A stable trace formula I. General expansions*, §7, (7.1)–(7.4).
This is the family used to return to $V$ after the finite-place argument
of *A stable trace formula III. Proof of the main theorems*, §9, pp. 130–131.

## Data at the two sets of places

* `HeckeRealization` identifies the cases of $X$ with Hecke systems. It
  supplies the regular normalizations and stable bases for quasi-split
  cases. Trace data are required at sets containing a finite place.
* `LeviData` fixes the Levi inductions, Weyl orders and Levi memberships
  in $X$. It assumes the restriction laws and semisimple support. When
  the group is quasi-split it requires quasi-split Levis and preservation
  of stable vanishing by the constant terms.
* `PlaceData` fixes the matching of tests and toral realization of the
  proper transfers at $V$. It lists local exceptions for the group,
  its Levis and the transfers, and gives an `EnlargementData` outside
  their union and $V$. The exceptions must account for any local
  restrictions on those choices.
* For each enlargement to $S=V\cup\{q\}$, both the group and its Levis
  have `ProductBasis` data. These specify membership at $S$, the
  elliptic preimage property of I §2, p. 31, the ordinary product basis,
  independence of bounded orbital integrals and their membership in the
  span of the extended ones. In the quasi-split case the ordinary regular
  products of `UnipotentStableTensors` are required as well.
* The ordinary and stable weights at the extra place are given. At
  each choice of identity parts the ordinary expansion `TestData` is
  required with `RationalIndexing` at $V$. This uses the splitting and
  central projection of the ordinary unipotent expansion described in
  `UnipotentRawExpansion`, following Arthur, *A measure on the unipotent
  variety*, Theorem 8.1 and p. 1273, and I §2, pp. 32–34.

## Construction

Membership of the enlarged cases gives elliptic support from the solution.
`UnipotentInductionStatement` then selects the identity parts. Applying
`RationalIndexing.finite` with `JordanLocalizationStatement` gives the
required finiteness for the original group and every proper Levi.
`EnlargementData.placeLevel` uses `TransferRowsStatement` in the two
product calculations. `OrdinaryProducts.productLaws` supplies all the
extended product identities and vanishing, and `RegularProducts.stableTensor`
supplies stability of tensor tests and nonvanishing of the extra stable
integrals. The new place itself witnesses the trace requirement.

At $V$, `AtIdentity` combines membership of the case, equality of the
place set and the identity part condition. The lower families and
`ToralImages.preservesIdentity` give the auxiliary choices. Closure of
$X$ proves membership at every step down to an auxiliary. For the group
and its immediate auxiliaries avoiding their respective exceptions,
`testLaws` obtains stable spanning from the Hecke normalizations and bases.
`sources` uses the same solution for every enlarged case. Once the
stable source conditions hold, `label_mem` and `flagLabel_mem` put the
resulting labels back in the range of this solution.

The construction uses the stated ordinary, trace and transfer inputs.
It leaves the comparison along Levi flags, including the local weighted
integral identity, separate from the construction of the family.
