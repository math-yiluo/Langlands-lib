# Strictly separated centres in the four-block case

`residual_speh_or_positive_paired_four_twists` concerns an irreducible
noncuspidal discrete summand with a canonical realization and four inducing
blocks satisfying the finite constituent and local component hypotheses.
It gives Speh shape or `HasPositivePairedFourTwists`. In the latter case
the inducing classes, up to permutation, are twists of one cuspidal class
trivial on the split centre by the four norm exponents
$$
 t+1/2,\quad t-1/2,\quad -t+1/2,\quad -t-1/2,\qquad 0<t\le 1/2.
$$
This necessary condition leaves open whether the second alternative occurs.

`HasDatumPacketEvaluation.four_positive` gives these exponents in packet
order outside Speh shape. In `four_pattern` the alternative with repeated
upper and lower levels would have every matched unit gap starting at or
before index one in zero-based indexing. `strict_of_boundsUnitStarts` then
contradicts the real part $1/2$ there. The other alternative gives the
displayed formula by setting $t=r-1/2$. In the antitone chamber, comparing
the two middle real parts gives $t=1/2$, so `four_ordered` leaves only
$(1,0,0,-1)$ outside Speh shape.

As in `GeneralLinearResidualFourTwists`, `speh_or_equalRankPacketSupport`
gives the packet and the permutation of classes when Speh shape fails.
`speh_of_class_equiv` transfers that failure to the packet, and the common
class identity transfers the four exponents to the original inducing data.
