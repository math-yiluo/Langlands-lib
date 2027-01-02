# Comparing valuation heights on matching pairs

For the local construction of the supplementary function in Arthur,
*A stable trace formula III*, §3, pp. 28–30, (3.2′), the projection of
heights must be compatible with the norm on the matched rows. This module
derives that compatibility from `NormData`.

## Descending the character identity

Let $F$ have characteristic zero and let $\chi$ be a rational source
character fixed by the source automorphism. For all rational pairs
$(\delta_1,g_1)$ and $(\delta_2,g_2)$ related by the norm chart,
`NormCharacter.rational_power` gives a common $d>0$ and a rational target
character $\varphi$ such that

$$\chi(g_1g_2^{-1})^d=\varphi(\delta_1\delta_2^{-1}).$$

Base change preserves the fixed character condition. The identity of
`MatchingPower.ratio` over an algebraic closure first gives an exponent
$e$ and a geometric target character. Choose a finite Galois field of
definition $L$ by `AffineCharacterFiniteGalois.exists_finiteGalois_character`.
Its character on the target ratio already has value $\chi(g_1g_2^{-1})^e$
in $L$, by injectivity of the embedding. Taking the norm character raises
this scalar to $[L:F]$ by `normCharacter_eval` and `Algebra.norm_algebraMap`.
Thus $d=e[L:F]$ works for all pairs.

## The projection for local transfer

Over a nonarchimedean local field, suppose the target ratio lies in the
common kernel of normalized rational character norms. Evaluating the
identity above with the integer order gives $d$ times a difference of
orders equal to zero. Cancelling $d$ and using the formula for each
logarithmic height coordinate gives `NormCharacter.equal_height`.

By `ordinaryChart_kernel`, equality of the projected valuation heights
of two auxiliary points gives exactly the required kernel condition on
their projections. Thus `TransferCentre.sameHeight_of_valuation` proves
`SameHeight` on rational matches. The comparison itself allows a twisted
target. For the valuation refinement `valuationHeight` of stable fibres,
we use the hypothesis that the target twist is the identity.

`TransferCentre.valuationProjection` applies `TransferCentre.projection`
to this refinement and to the pullback of the given continuous transfer
parameters. It uses a transfer centre and a compatible inclusion of
source centres. The resulting norm agrees with the pullback on the closure
of matched parameters by `TransferCentre.norm_on_closure`. Outside that
closure the construction allows a change of norm. The condition that
norms in the closure of ambient-regular source parameters have occupied
fibres passes to the result by `valuationProjection_limits`.
