# Auxiliary choices on elliptic classes and comparison in a common quotient

Arthur, *A stable trace formula I*, §4, pp. 57–60, attaches auxiliary
choices and transfer to elliptic data. Lemma 7.1 in §7 concerns choices
at the good places. The fibre-product comparison in §6, pp. 82–83,
motivates the following use of the common refinement and the change
of test functions. The results here assemble the named inputs of
`AuxiliaryCharacter`, `AuxiliaryCocycle`, `AuxiliaryTwist` and
`AuxiliaryTwistTransport`.

## An elliptic class

`Setting.EellOutside.withAuxiliary` starts with a class in
\(\mathcal E_{\rm ell}(G,V)\), a Weil model, a normalized torus pairing
and `Attached.ExistenceStatement`. Quotient induction gives a relevant
elliptic datum unramified outside \(V\). `Setting.realizationTransport`
and `Setting.isRelevant_iff` give a relevant realization of this very
datum. The proof uses `centreCoordinates` on the ambient and realized
groups and `Setting.coefficientIndependence` in `Setting.iota_eq`.
It obtains the coefficient of the image class in
\(\mathcal E_{\rm ell}(G)\) from that representative.

The first branch of the existence input supplies an attached auxiliary
choice. If the realized local groups at finite places outside \(V\)
are unramified, its second branch supplies an attached choice unramified
outside \(V\), also after forgetting to the auxiliary type used for
transfer. The two choices may differ.

## Two choices over one realization

`Attached.exists_refinement` applies `Attached.DominationStatement` to
two attached choices and `Attached.Hom.CocenterStatement` to each arrow
of the resulting `FibreComparison`. It uses the normalized pairing to
choose weight one on the first arrow via `Cocenter.trivial` and
`weight_trivial`. The resulting `Refinement` retains the common
unramified condition for every admissible pair of inputs to that
condition, including after forgetting. Its second arrow has the
projected ratio of `FibreComparison.ratio_right`.

`Refinement.Comparison` takes central maps, analytic hypotheses and
local transfer comparisons for the two arrows. There is a single
choice of transfer data on the refinement. The maps `leftMap` and
`rightMap` use the weighted pullbacks of `AuxiliaryTwistTransport`
and the descent of `AuxiliaryTransport`. At a finite place,
`left_finite` evaluates the first map as ordinary pullback and
`right_finite` evaluates the second as pullback times the inverse of
the localized automorphic character. At infinity the block maps use
`jointOp` with the product of the corresponding weights.

Assume `TransferData.Hypotheses` for all three choices. At a common
finite stage containing the exceptional sets, `stableAt` takes two
transfers of the same test. Transporting each to the refinement and
using `TransferData.uniqueAt` gives equality of every stable orbital
value there. For adelic tests, `stable` needs only ordinary orbital
equivalence of the two sources after reindexing. The proof transports
the two matches by `MatchingFamily.Transports.adelic`, changes the
source by `TransferData.congr_source`, and applies `TransferData.unique`.
Thus the transformed targets determine the same class in the common
stable quotient. Existence of the auxiliary choices, the two comparison
maps on central tori, and the local analytic and matching hypotheses
are distinct inputs to this argument.
