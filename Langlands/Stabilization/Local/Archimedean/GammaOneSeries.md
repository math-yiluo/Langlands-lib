# The series for $\Gamma_1$

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
IX.5.4, printed p. 1070 (PDF p. 510), give the series between (4) and (5).
For every complex $s$ outside the nonzero integers the second part of
`GammaOneSeriesStatement` states

$$
 \lim_{N\to\infty}\sum_{k=1}^{N}(-1)^k\frac{k}{s^2-k^2}
 =\Gamma_1(s).
$$

`gammaOneTerm s k` is the summand. The Lean sum runs over `Finset.range N`
with $k=j+1$ and the limit uses `Tendsto` along `atTop` in $\mathbb N$.
The order matters since the norm of the summand is asymptotic to $1/k$.
In particular, at zero this is the alternating harmonic series starting
with $+1$.

The function on the right is `gammaOneReg` from `GammaOne`. With
$\psi=\Gamma'/\Gamma$ it is

$$
 \tfrac14\left(\psi(1+s/2)+\psi(1-s/2)
             -\psi((1+s)/2)-\psi((1-s)/2)\right).
$$

Shifting the first two terms of the printed digamma expression by one
cancels the two reciprocal corrections for $s\ne0$ in this domain and
retains the holomorphic value at $s=0$. This avoids evaluating the
totalized digamma at its pole there.

## An absolutely summable difference

The first part states an auxiliary formula for $z,w\notin\{0,-1,-2,\ldots\}$,

$$
 \psi(z)-\psi(w)=\sum_{n\ge 0}
       \left(\frac{1}{w+n}-\frac{1}{z+n}\right).
$$

Here `HasSum` uses the filter of finite subsets. This auxiliary identity
comes from Euler's limit `Complex.GammaSeq_tendsto_Gamma` in Mathlib.
Taking the logarithmic derivative at $t=0$ of

$$
 \frac{\Gamma(z+t)\Gamma(w)}{\Gamma(w+t)\Gamma(z)}
 = \prod_{n\ge0}\left(1+\frac{t(z-w)}{(z+t+n)(w+n)}\right)
$$

gives the difference on the left and the indicated series on the right.
The product converges locally uniformly near zero since its corrections
are bounded by $4|z-w|/n^2$ for $|t|<1$ and sufficiently large $n$.
Applying the identity with $(z,w)=(1\pm s/2,(1\pm s)/2)$, adding and
dividing by four gives consecutive pairs of the printed series. The
unpaired odd term tends to zero. This result concerns convergence at each
fixed $s$. The strip bounds in (5) are a separate assertion.
