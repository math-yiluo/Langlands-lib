# Periodic tests on regular elliptic powers

`IsKPEllipticPeriod σ K g z m` means that $m>1$, the coset $gK$ has period $m$ with central multiplier $z$ in the sense of `HasKPCosetPeriod`, and for every natural number $k$ prime to $m$ the entire coset $g^kK$ projects to regular elliptic $n$th powers. Here $n$ is the degree of the cover.

## Construction

`exists_kpEllipticPeriod_of_star` starts with an admissible representation of a twisted cover of a positive rank general linear group over a nonarchimedean local field of characteristic zero. Given a nonzero character value at the normalized star of an element with regular elliptic $n$th power, it constructs such a period with $K$ compact open and with nonzero trace on the indicator of $gK$.

Take $g$ to be the star in question. By `kpRegularStarOpen` and openness of the regular elliptic locus, a neighbourhood of $g$ lies over regular elliptic powers. Intersect it with a neighbourhood on which the character distribution is the given nonzero constant times Haar integration. The torus of the projection of $g$ has compact representatives modulo scalars. The lifted compact window from `KPEllipticTorusCompactWindow` then gives compact representatives for powers of $g$ modulo the centre of the cover. Apply `IsKPCompactModuloCentre.neighborhood` with degree $n$ to this intersection. The integral of the translated indicator is the nonzero Haar mass of $K$.

To verify the support requirement, `isKPEllipticPeriod_of_coset` uses that $n$ divides the chosen period and its multiplier is a central $n$th power. For $k$ prime to the period, `HasKPCosetPeriod.return_pow` puts a power of each point of $g^kK$ in a translate of $gK$ by a central $n$th power. Such a translation preserves the required locus, since the projection is surjective and multiplication by a central element preserves regular ellipticity. Hence for the projection $x$ of the original point we have $x^l=a^n$ regular elliptic and $kl=1+nt$. The root $x$ is regular elliptic by `kpTrace_elliptic_of_power`. Both $a$ and $x$ centralize $x^l$, so they commute by regularity. Consequently
$$\big(a^k(x^t)^{-1}\big)^n=x^{lk-nt}=x.$$

## Finiteness

For an indexed family of admissible representations with common central character and complex weights bounded away from zero on their support, assume that the weighted traces are summable for each test supported over regular elliptic powers. `IsKPEllipticPeriod.finite` proves that only finitely many weighted traces are nonzero on the indicator of the constructed coset. Indeed `kpCosetTest_support` allows one to apply the summability hypothesis to every coprime translate required by `HasKPCosetPeriod.finite`. The conclusion also applies to any other compact open subgroup and coset satisfying the same period condition.
