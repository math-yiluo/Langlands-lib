# Normalized rank-one integrals on compact test jets

These two statements implement the rank-one pole cancellation of Kazhdan
and Patterson, *Metaplectic forms*, Proposition I.6.1, p. 102, on compact
test jets with values in a complex Banach space. In each chart the operator family
is holomorphic in operator norm for \(\operatorname{Re}u>-1\). Its value on
an admissible jet for \(\operatorname{Re}u>0\) is the corresponding weighted
root integral times the indicated reciprocal gamma factor.

`KPRealRankOneJetNormalizationStatement` uses a continuously differentiable
angle chart \(B\) and jets of order \(q>1\). The odd-parity condition is that
the evaluations at \(B(0)\) and \(B(\pi)\) sum to zero. The reciprocal factor
is \(\Gamma_{\mathbb R}(nu+p)^{-1}\). The proof applies cotangent substitution
and the Banach-valued real angle normalization to the amplitude obtained by
evaluating the jet along \(B\).

`KPComplexRankOneJetNormalizationStatement` uses a continuous polar chart
\(B\) of class \(C^2\) for signed radial parameter in \((-1,1)\) and jets of
order \(q>2\). The angular integral of the jet is assumed to agree for
\(0<t\le 1\) with the order-\(d\) angular average of a disk amplitude,
continuous on the unit disk and of class \(C^2\) on the disk of radius
\(1/2\). The reciprocal factor is
\(\Gamma_{\mathbb C}(n(u+|d|/2))^{-1}\) with Tate's convention
\(\Gamma_{\mathbb C}(s)=2(2\pi)^{-s}\Gamma(s)\). The root integral uses
Euclidean area. Kazhdan and Patterson use \(L(s)=(2\pi)^{1-s}\Gamma(s)\)
and twice Euclidean area (§I.6, pp. 101–102). At the same spectral argument
and for the same kernel, the chart value is \(\pi/2\) times their value
\(L(s)^{-1}I\).
The polar substitution identifies the two radial Mellin integrals, so
the Banach-valued complex polar normalization gives the continuation for
that jet.

The cleared jet numerators use the clearing factors \(u\) and
\(4u(u+1/2)\), respectively. The compact jet normalization theorem
divides them in operator norm and identifies the resulting values with
the individual continuations.
