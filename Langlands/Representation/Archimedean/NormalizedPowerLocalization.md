# Normalized averages of powers of a peak

Let \(p:X\to[0,1]\) be continuous, equal to one only at \(x_0\), with compact
superlevel set \(\{p\ge 1/2\}\). Let \(\mu\) be a locally finite Borel measure
positive on nonempty open sets. `NormalizedPowerLocalizationStatement` considers
a Banach-valued family \(F_a(x)\) whose members are almost everywhere
strongly measurable with respect to \(\mu\). For each \(\varepsilon>0\),
there is a common open neighborhood of \(x_0\) on which
\(\|F_a(x)-w\|\le\varepsilon\) for every \(a\). The theorem assumes a
nonnegative function \(W\) that bounds \(\|F_a(x)-w\|\) everywhere and
a power \(N\) for which \(p^N\) and \(p^N W\) are integrable. It proves
positivity of the normalizing mass, integrability of each weighted vector,
and uniform convergence
\[
 \left(\int p^{N+n}\,d\mu\right)^{-1}
 \int p^{N+n}F_a\,d\mu \longrightarrow w.
\]

The proof bounds \(p\) by a constant \(r<1\) off a common neighborhood
where \(\|F_a(x)-w\|\le\varepsilon/2\). The bound follows from the maximum
on the part of \(\{p\ge 1/2\}\) outside that neighborhood. For \(r<s<1\),
a finite positive-mass neighborhood with \(p>s\) gives the lower bound
\(b s^{N+n}\) on the mass. Pointwise domination by
\((\varepsilon/2)p^{N+n}+r^n p^N W\) bounds the centered numerator. Dividing
by the mass leaves \(\varepsilon/2\) plus an error bounded by a constant
times \((r/s)^n\).

The normalization is derived from the use of high powers of a compact
peak in Bernstein and Krötz, *Smooth Fréchet Globalizations of
Harish-Chandra Modules*, Section 12.1. It applies to vector-valued
opposite-cell integrands when one power of the peak provides the required
integrable envelope. [arXiv:0812.1684v3](https://arxiv.org/abs/0812.1684v3)
