# Simultaneous normalized transfer in rank two

`KPRankTwoNormalizedTransferStatement` concerns the twist-zero Steinberg
cover over a nonarchimedean local field of characteristic zero containing a
primitive $n$th root of unity. The pairing is the inverse Hilbert symbol,
and the extension carries the topology of the given local splitting data.

For each anti-genuine Schwartz–Bruhat test $\tilde f$ for the chosen faithful
coefficient character, the statement asks for an ordinary test $f$ satisfying
`KPStarOrbitalMatch` at every $x$ with $x^n$ regular semisimple. It also asks
that **every** such match work simultaneously for all admissible pairs related
by `IsKPCharacterLift`. If covering Haar measure $\nu$ pushes forward to
$s\mu$ for ordinary Haar measure $\mu$, the required equality is

$$
\operatorname{tr}\tilde\tau(\tilde f\,d\nu)
 = \operatorname{tr}\tau((d^{-1}|n|_F^2s) f\,d\mu),
\qquad d=\texttt{kpCharacterLiftConstant}(F,2,n,0).
$$

This is an internal formulation combining the even-degree orbital transfer
`kpRankTwoOrbitalTransfer` and the odd-degree specialization of
`kpMatrixPowerTransfer` with the rank-two character integral formula
`RankTwoMatching.integral_transfer`. Keeping the scalar `kpMatchedTraceScale`
explicit allows a separate choice of Haar measures at each finite place.
