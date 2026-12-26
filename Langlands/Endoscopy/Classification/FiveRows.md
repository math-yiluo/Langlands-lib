# Packet induction through standard degree five

This is a bounded application of the induction in
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets*, arXiv:2410.13504v3, §§1.6 and 1.10, especially
Hypothesis 1.10.4 and Theorem 1.10.5. The bound comes from `DegreeFiveMixed`.
The local calculation uses `FirstMixedPackets` and `OriginInduction`.

## Two supplementary calculations

At an index $G$ let the tempered and co-tempered results be available in
the form `PureRange`. The two fields of `IsolatedDegree` suffice for
`PadicCoPrinciples.isolationStep` in standard degree at most five.

1. Supply `IsolationAt` for each parameter outside both pure ranges.
   `PureRange.atKey` gives `FirstPacket` for every parameter. For a mixed
   parameter this includes membership in `GlobalCase` by the dimension
   bound and the paired models. No proper mixed induction is needed.
2. With these local results available, supply `OriginAt`. It requests
   general linear strings and a single proper induction calculation in
   row coordinates only on co-tempered parameters that are non-tempered
   and fail the distinct-good condition. `FirstPacket.unitary_of_origin`
   applies the proper calculation there using strictly smaller conclusions.
   For a tempered parameter the pure range already gives unitarity. For
   the remaining parameters unitarity follows from the earlier global
   comparison and discrete realization at that key.

The proof takes the tempered results from the binary and early rows and
the co-tempered results from `PadicCoPrinciples.co`. It constructs the
full local conclusion `PadicAt`, including positivity outside `GlobalCase`.
On this complement the earlier fibre hypothesis is vacuous. In the final
implication ECR2 extracts the global comparison from the supplied earlier
one. After unitarity, the spectral comparison gives the complete conclusion.

## Evaluation at a single key

`belowFive` uses well-founded induction on standard degree strictly below
a bound $N\le5$. In degrees at most three `pureStep` applies, using
preservation of dimensions by duality in degree three. The only other
possible degree is four, with $N=5$, where `isolationStep` applies. At
each smaller index `PadicPrior` supplies the earlier input after the local
relations and the spectral comparison after unitarity.

`packetThroughFive` uses these smaller conclusions for $G$ of degree at
most $N$. Besides the comparison principles and pure rows through the
bound, it assumes dual dimension compatibility if $N\ge4$, the indicated
prior below $N$, and `IsolatedDegree` for all degree-four indices if
$N=5$. At the selected key only a mixed parameter requires isolation. The
conclusion gives `FirstPacket`, including the two normalizations, constancy
on label fibres and the scalar relation with its stated regularity
condition. Unitarity is a further implication from `EarlierAt` and
`OriginAt`, each restricted to its own range. Choosing $N=G.\mathrm{degree}$
keeps every required spectral comparison strictly below the target.
