# A peak on the full Hermitian strip

For the multiplier argument of Arthur, *A stable trace formula III*, §4, pp. 49–50, one needs to control the transform on a strip as well as at the spectral parameters that occur in the trace. This construction specializes the orbit peak of `Laplace` to the entire set of Hermitian parameters in that strip.

Let $W$ act by linear isometries $\rho$ of a real inner product space $V$. An element of `HermitianStrip ρ r` is a continuous real-linear $z:V\to\mathbb C$ such that
$$
\operatorname{Re} z(v)\le r\|v\|,\qquad
z(\rho(w)v)=-\overline{z(v)}
$$
for every $v$, with a single $w\in W$ in the second condition. Evaluating the first inequality also at $-v$ gives the operator norm bound on the real part when $r\ge 0$.

The contragredient action preserves these conditions. The real-part inequality follows by isometry, and conjugating the witness $w$ gives the Hermitian identity for the transformed parameter. In particular negative complex conjugation stays in each orbit. With $W$ finite and $V$ finite dimensional, `peak` applies `exists_laplace_peak` to the injective inclusion of this space in the complex dual. It yields a smooth invariant test supported in a ball of positive radius whose Fourier–Laplace transform equals one at the specified parameter, has norm at most one throughout the strip, and has norm strictly less than one away from the target orbit.

`powers_tail` applies to any smooth invariant test $f$ supported in the ball of radius $N$. Given $\delta>0$ and $r\ge 0$, it provides one $R$ for all positive integers $n$. The convolution power is supported in the ball of radius $nN$, has transform $\widehat f^n$ everywhere, and has transform of norm at most $\delta^n$ on the part of the strip with $\|\operatorname{Im}z\|\ge R$. This follows from `laplace_tail` for the original test and `BoundedTest.powers`.
