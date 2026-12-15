# Estimating the pole from the original traces

`IsPoleNumerator` gives an internal sufficient condition for applying
`KPRankTwoPoleRemainder` before inserting the unramified Hecke factors.
The functions $d_i$ are integrable with summable $L^1$ norms and summable
values at zero. A summable family $B_i$ bounds the first differences by

$$
|d_i(s)-d_i(0)|\le B_i|s|\qquad (|s|\le 1).
$$

## An integrable bound

Write $G(s)=e^{-\pi s^2}$. The inequality $1+x\le e^x$ gives
$0\le 1-G(s)\le\pi |s|$ on the unit interval about zero. There the
triangle inequality bounds $|d_i(s)-d_i(0)G(s)|$ by
$(B_i+\pi |d_i(0)|)|s|$. Outside that interval, the absolute value of
$2\pi i s$ is at least one. Thus the divided remainder is bounded almost
everywhere by

$$
(B_i+\pi |d_i(0)|)\mathbf 1_{[-1,1]}(s) + |d_i(s)|+|d_i(0)|G(s).
$$

`IsPoleNumerator.remainder` integrates this majorant and sums its three
parts. `IsPoleNumerator.tendsto` applies `tendsto_tsum_pairedPole` to two
such families with common values at zero and arbitrary unitary lines.

## Ordinary scattering traces

`tendsto_scattering_pairedPole` uses the ordinary adelic sections of
`KPRankTwoScatteringWord` with two matrix weights and the same coordinates
and test images. The empty-word traces for both weights must satisfy the
criterion above and agree at zero. The convolution formula factors the
same mixed word out of both weighted traces, so it factors out of their
paired pole. The opposite norm twists give unitary parameter lines. The
limit of the sum of pole integrals is therefore the sum of the weighted
traces with the given word evaluated at zero. The section covariance,
unitarity of the initial parameters, and bounds on the two empty-word
traces are hypotheses of this calculation.
