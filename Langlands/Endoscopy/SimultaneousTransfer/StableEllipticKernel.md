# Detecting stable cuspidality on the base of an auxiliary extension

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.3.1, pp. 57–58, defines stable cuspidality by vanishing of
proper stable restrictions and discusses the version with an auxiliary
central character. The stable summands in I.4.12 (2), p. 97, use these
subspaces. This module derives a criterion for the stable restriction
maps in `LocalCoordinates`, working with the auxiliary extension and
the prescribed central character.

For a stable space `Y`, `Y.elliptic` consists of stable orbital classes
whose nonzero evaluations at regular points upstairs project to elliptic
points downstairs. Ellipticity is the fixed cocharacter condition
`EllipticAt`. No regularity hypothesis is imposed on the projection.
`StableSpace.Covers` asks for a list of auxiliary Levi charts whose
downstairs charts represent, up to rational conjugacy, the twisted
centralizers of all noncentral rational cocharacters admitting a twisted
fixed point.

`TargetLevi.not_avoids_of_project` lifts a rational conjugacy into a
downstairs chart. Lift both the conjugator and the Levi point using
surjectivity for the two auxiliary extensions. The two resulting points
upstairs differ by a central element since their projections coincide.
Conjugation and central translation preserve the ambient regular model.
Semisimple descent now gives regularity in the upstairs Levi, hence a
common row. Translating by the inverse central element puts this row
in the original geometric conjugacy class.

`Covers.le_elliptic` applies this lifting to a putative nonzero
evaluation with nonelliptic projection. A fixed noncentral cocharacter
places a rational conjugate of the projection in a listed chart by
`LeviCoordinates.mem_chart_iff`. The lifted common row contradicts
`TargetLevi.avoids_of_ne` for a zero restriction. This uses stable
covariance with the given central character.

Conversely, when the downstairs chart is proper, every common regular
row projects into a nonelliptic locus by `LeviCoordinates.not_elliptic`.
The stable restriction formula and separation on common rows give
`restrict_elliptic`. Together these arguments prove
`Covers.kernel_eq` for a covering list of proper charts, under the
descent laws and semisimple descent. `LocalFamily.stableCuspidal_of_elliptic`
uses just the converse for both relevant and irrelevant restrictions,
without requiring coverage or matching tests.
