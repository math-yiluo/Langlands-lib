# Classical transfer with toral trace pairings

`Langlands.Endoscopy.Tempered.TraceCartanStatement` combines the trace
calculations of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix D.5,
pp. 190–195, with the transfer product of Lemma D.3.1. Work over a finite
extension $F$ of $\mathbf Q_p$ in universe zero with a nontrivial unitary
additive character $\psi$ and a common self-dual additive Haar measure.

## Trace coordinates

For $a\in F^\times$ let $E=F[X]/(X^2-a)$ and
$E_0=\ker(\operatorname{Tr}_{E/F})$. These are `TraceCartan.Extension`
and `TraceCartan.TraceZero`. They also make sense for square $a$, when
$E$ is split. With $s,k,z,m$ nonnegative, `TraceCartan.Blocks` is
$$
F^s\times E^k\times E_0^z\times E_0^m.
$$
`TraceCartan.pairing` takes the sum of the following pairings on the four
blocks, using coordinatewise summation within each block.

| Block | Pairing on one coordinate | Contribution to `CartanLines` |
| --- | --- | --- |
| $F$ | $2xy$ | one trivial line |
| $E$ | $\operatorname{Tr}_{E/F}(xy)$ | one trivial and one quadratic line |
| $E_0$ | $\operatorname{Tr}_{E/F}(xy)$ | one quadratic line |
| middle $E_0$ | $\operatorname{Tr}_{E/F}(xy)/2$ | one middle line |

The split symplectic and odd orthogonal formulas take $s=n$ and the other
counts zero. For even orthogonal rank $n\ge 1$, use $s=n-1$, $z=1$ and
$k=m=0$, with $a=1$ available in the split case. The unitary formula takes
$k=\lfloor n/2\rfloor$, $m=n\bmod 2$ and $s=z=0$.

## Hypotheses and result

`TraceCartan.Realizes β C` requires a linear isomorphism from these blocks
times two opposite summands to the space of the symmetric nondegenerate
form $\beta$. Each opposite summand is orthogonal to itself and to the
blocks, and the restriction to the blocks is the trace pairing above.
Here $C=(s+k,k+z,m,a)$. The first conclusion is the full Weil index
$$
\gamma(\psi)^{s+k}\gamma(a\psi)^{k+z}\gamma((a/2)\psi)^m.
$$

For `CartanLines.Endoscopic C C₁ C₂`, impose these hypotheses on the
source and on each endoscopic factor. The primed form must have diagonal
equal to the sum of the two factor diagonals under an additive homeomorphism.
Let $P$ denote `CartanLines.tateProduct`. Assume the splitting-normalized
denominator $\Delta_{\rm opp}$ is nonzero and
$$
\Delta_{\mathfrak w}=\frac{P(C)}{P(C_1)P(C_2)}\Delta_{\rm opp}.
$$
The second conclusion is that `fourierTransferFactor` times
`normalizedNilpotentFactor Δw Δopp 1` equals one. This uses the quotient
appropriate to the choice of orbit on p. 190. Establishing that orbit
comparison, the splitting formula, the toral descriptions on the Lie
algebras and the lattice decompositions for particular groups remains
separate from this calculation.
