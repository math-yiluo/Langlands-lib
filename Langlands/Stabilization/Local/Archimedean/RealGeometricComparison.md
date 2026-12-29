# The real K-space orbital identity

`RealGeometricComparisonStatement` gives a conditional form of the two
links used in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, IX.7.4, p. 1108, and derives (1). The links are IX.5.13(5)
on components and IX.7.1(i), pp. 1101–1103. For the latter the source
refers to VIII.4.1. The regrouping used here is
`LinkExpansion.RegroupStatement` from `EndoscopicLink`.

Let `L` index the K-space Levis, with bottom the given Levi and top the
ambient space. Write `c` and `c'` for the ordinary and endoscopic compact
theta maps. `RealLeviSlots` assigns each component Levi to its index in
`L` and supplies coordinate projections on the almost compact spaces `V`.
`Coordinates` specifies the components of `c` by the ordinary compact
recursion and its top coordinate by the compact inclusion. Only the
projection at the assigned index is used. `row` sums the invariant
extensions over the matching component Levis. `ordinary` computes the
invariant integral at the top on compact tests by the subtraction of
`RealInvariantRows`.

The endoscopic inputs are the transfers `E`, spaces `U` of stable regular
distributions and real families `P` of IX.6.10. For an individual datum,
`RealIntegralDatum.invariant` applies the stable subtraction and weighted
endoscopic sum to the invariant integral before compact subtraction.
`Fibres` makes three assumptions at the given test and distribution.

* The values of `c'` assemble on the projected fibres with the specified
  factors.
* Each stable compact integral in the family has the stable link expansion
  in those coordinates.
* On the top compact value the lower endoscopic sum is the individual
  invariant integral.

These are hypotheses on `LinkExpansion` data, including for any principal
datum present. Application with the principal convention requires the
corresponding stable link and identifications. No existence of fibre data or
descent of stable rows is asserted here.

The ordinary and endoscopic compact sums expand over `L`. On a proper
interval assume equality of the compact theta maps above the bottom and
agreement of the invariant rows below the top by induction. **(Hyp)** is
the additional equality on all compact tests between the sum of the
individual invariant integrals and `ordinary` on the transferred
distribution. Under these hypotheses the endoscopic compact integral minus
the ordinary one equals the bottom row on the difference `c' − c`. Thus
agreement of those two bottom maps implies agreement of the integrals.
The identities hold on every decomposition by `leviTransferSum`.
Independence of decomposition is treated separately in
`RealEndoscopicIntegral`.
