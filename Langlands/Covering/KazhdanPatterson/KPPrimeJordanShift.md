# The weighted shift for an irreducible prime Jordan block

`KPPrimeJordanShift` combines the prime block calculation for Kazhdan–Patterson, *Towards a generalized Shimura correspondence*, §5, with the cyclic determinant slice comparison. It is an internal reduction, proved by `kpPrimeJordanShift`.

Let $g=su$ be a topological Jordan decomposition over a characteristic-zero nonarchimedean local field $L$. Suppose both factors are integral units, $s$ has irreducible characteristic polynomial of prime degree $d\le r$, $s^n=xI$ and $g^n$ is regular semisimple. Assume $n$ is a valuation unit, coprime to all composite numbers through $r$, with primitive roots in $L$ and the coefficient base field $F$. For either orientation of the Hilbert weight and a faithful coefficient character, the reduction of $g$ has irreducible characteristic polynomial and there is a presentation
\[
 u=\eta(I+\pi^a b)
\]
with $\pi$ a uniformizer, $a$ nonnegative, $\eta$ a principal scalar unit, and $b$ an integral unit with irreducible reduction. For these data the relative unit comparison between $g$ and $u$ holds with inverse Hilbert determinant weight whenever the left constant times $(-1)^{(d-1)a}$ times the cyclic slope scaling factor at determinant order $ad$ equals the right constant.

The determinant of $s^n$ shows that $x$ is a unit. Apply `kpResidualScalarPower` to $s$. Convergence of residue-characteristic power iterates of $u$ implies that some iterate reduces to the identity. Its reduction commutes with the irreducible reduction of $s$, so `kpCentralizer_pow_char` forces $u$ itself to reduce to the identity. Hence $g$ reduces to the same matrix as $s$. If $u$ were scalar then $g^n$ would have characteristic polynomial a repeated linear power, contradicting separability. Now `kpPrimeUnitRescaling` gives the presentation, `kpIrreducibleHilbertWeight` gives full order and unit triviality, and `kpResidualUnitShift` gives the comparison.
