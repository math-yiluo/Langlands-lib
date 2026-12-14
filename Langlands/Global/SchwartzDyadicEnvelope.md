# Positive Schwartz envelopes by dyadic dilation

For a complex Schwartz function $f$ on a finite-dimensional real normed space, `exists_schwartz_envelope` produces a real Schwartz function $ψ$ with

$$ (1+\|x\|)|f(x)| ≤ ψ(x). $$

The extra factor controls the tail of a test by a small multiple of the same nonnegative majorant. This construction is derived for extending limits of positive integrals from compact tests to Schwartz tests.

Let $a_n$ be `schwartzTail f n`, the supremum of $(1+\|x\|)|f(x)|$ on $1+\|x\|≥2^n$, with zero contributed elsewhere. Decay of order $k+2$ bounds $a_n$ by a constant times $2^{-n(k+1)}$. Thus $a_n 2^{(n+1)k}$ is summable for every $k$.

Rescale a nonnegative smooth compactly supported bump to obtain $g≥1$ on the open unit ball. Sum $a_n g(2^{-(n+1)}x)$ over $n≥0$. For every derivative order and polynomial weight $k$, the weighted derivative norm is bounded by the corresponding seminorm of $g$ times $a_n 2^{(n+1)k}$. Uniform summability justifies differentiation and gives all Schwartz bounds for the sum. If $2^n≤1+\|x\|<2^{n+1}$, the term of index $n$ alone gives the required lower bound.
