# Ordinary and refined classes of the common integral twists

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4,
pp. 153–154, first chooses a common set of ordinary representatives
in (3)–(4) and then refines each one by the transporters of (5)–(6).
This module works with `D₀ : CommonTwists B₀` and `J : D₀.Refined`.
These supply the common integral matching data, the two Levi faces,
the translated class, its projection and the transporter comparison.

## The ordinary labels

`CommonTwists.classEquiv` specializes the inclusion map (4) of
`DiagramClassQuotient` to the barred class of the matching parameter.
The common indices `D₀.Classes` are the stable-orbit quotient at
the shifted base point `D₀.x`. For each index `q`, `J.ordinaryPoint q`
projects its representative back to the smaller covering Lie locus.
The projection has this locus as its image by `Projection.image_eq`
and `Shift.stable_eq`. Applying the central shift recovers precisely
the original representative by `Projection.right`.

`J.ordinaryEquiv` takes the ordinary class of this projection.
By `rationalClass_shift_iff`, equality is tested on the original
representatives, which separate the labels. Every covering point
shifts into their locus, so coverage gives surjectivity.
`J.largerEquiv` composes this bijection with (4).

## The covering labels

For `c` in `J.Index`, the point `J.point c` uses the inverse
transporter on the left, as in $a^{-1}X_{\rm SC}a$ in (5).
`Projection.shift_pointAt` gives the same inverse action after
shifting. This proves `ordinaryEquiv_point` because the shifted
point is in the ordinary orbit with label `c.1`. Applying (4)
gives `largerEquiv_point`. Thus the fibre in `J.Index` over the
larger ordinary class of `q` is the set of pairs with first
coordinate `q`. `fibreEquiv` identifies it with `SCOrbitIndex`
for the actual rational covering homomorphism at that representative.

`J.coverEquiv` sends a refined index to the class of the scalar
extension of its point in the stable-orbit quotient for the covering
group based at `J.X₀`. `GeometricLie.extend_representatives` transports
separation and coverage from `J.reps` to that quotient. `card_cover`
expresses its cardinality as the sum of the sizes of the individual
orbit index sets, using the cardinality of the finite dependent sum.
This count concerns covering classes. The multiplicity of a twisted
group class also involves the component group of its centralizer.
