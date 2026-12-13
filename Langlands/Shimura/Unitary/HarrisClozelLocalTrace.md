# Stable local matching and the trace identity

`HasPlaceMatching` requires the stable fibre identity at each place in a finite set
$T$ of rational places. It ranges over all rational twisted norms that are regular
and unitary, all local base points of their twisted fibres and all choices of class
representatives and unitary conjugators. The two sets of local measures come from
adelic Haar factorizations `NE` and `NF`.

`divisionTwistedTrace_eq_scaled_unitaryTrace_of_placeMatching` assumes the signature
charts, rank or compact-place condition, quasi-split condition at nonsplit finite
places, and reductivity hypotheses of the signature trace comparison. It requires
regular twisted norm support at a finite division place, associated real factors,
the distinguished elliptic condition and regularity of contributing unitary points.
In addition to the division factorization over $F$, both tests must factor over
$\mathbb Q$ with the prescribed good levels outside $T$, which contains all infinite
and bad rational places. Under `HasPlaceMatching` the identity is

$$
\operatorname{tr}(R(\varphi)I_\theta)
  = c\,\operatorname{tr}(r(f))/2,
\qquad c=2^{\mathrm{divisionPositiveCentreRank}(F,A)}
  \cdot\mathrm{divisionRationalHaarScalar}(D)\cdot
  \mathrm{NE.scalar}/\mathrm{NF.scalar}.
$$

## Origin and proof

This is a consequence of the weighted fibre calculation in `HarrisClozelTotalWeightScaling`
and the trace identity in `HarrisClozelSignatureTrace`. The predicate collects the
local hypotheses of the former across rational norms. `HasPlaceMatching.weights`
transfers unimodularity along the rational adelic equivalence and applies the fibre
calculation to the norm supplied by each rational unitary point in the matching
hypothesis. This gives equality of the total weights for $\varphi$ and $cf$.
A contribution to the average of $cf$ gives one for $f$ by linearity. Thus the same
regularity hypothesis applies. The signature comparison gives the identity with $cf$
on the unitary side. Linearity of the integrated action and the trace of the trace-class
operator extracts $c$, leaving the obstruction factor $1/2$.
