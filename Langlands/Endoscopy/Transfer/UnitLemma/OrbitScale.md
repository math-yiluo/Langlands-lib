# Nonstandard scale factors from the pinned root orbits

In the passage to the nonstandard Lie identity, Waldspurger,
*L'endoscopie tordue n'est pas si tordue*, §5.12, p. 73, uses the fact
that the scales involve two and the sizes of the root orbits of the pinned
action. Section 4.10 requires scales of valuation zero at the residue prime.

For a `NormChart` and an absolute root $i$, let $m$ be the size of
`TwistedTransferFactor.twistOrbit N i`, the orbit used in the root norm.
`OrbitScale N q` means that for some such orbit $q=a/b$ with $a,b$ natural
divisors of $2m$. This allows, in particular, $2m$, $2/m$, $m/2$ and
$1/(2m)$.

`OrbitScaleStatement` says that $m$ is positive and divides the order of
the pinned automorphism of the source torus. Consequently if $p$ is odd
and prime to that order, every such $q$ is positive and both $q$ and
$q^{-1}$ satisfy `Nonstandard.RatPrimeUnit p`. The coprimality condition
is the one in the conclusion of `TwistRootStatement`. The assertion is
about the indicated scales. It leaves the identification of a given
nonstandard triple's scales with orbit data to the construction of the
triple.
