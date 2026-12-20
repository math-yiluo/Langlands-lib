# Traces of the classical torus involutions

`Langlands.Endoscopy.Tempered.torusSpectrum` proves
`TorusSpectrumStatement`. It computes the multiplicities used in AGIKMS,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix D.5,
pp. 192–195, by the traces of two projections.

First compute the trace of negative reversal on the standard coordinate
basis of $\mathbf C^n$. Its diagonal entry at $i$ is $-1$ if $n-1-i=i$
and zero otherwise. For even $n$ there is no such index. For odd $n$ only
$\lfloor n/2\rfloor$ contributes, so the trace is $-(n\bmod 2)$.
The split identity has trace $n$ and the even orthogonal operator has trace
$m-1$ by addition of the traces on the two factors. Dimension, trace and
the involution property are preserved by conjugation.

Put $p=C.\mathrm{trivial}$ and $q=C.\mathrm{quadratic}+C.\mathrm{middle}$.
The preceding computation gives dimension $p+q$ and trace $p-q$. For each
sign, the proof verifies that $(1\pm\sigma)/2$ maps into the indicated
eigenspace and restricts to the identity there. `LinearMap.IsProj.trace`
identifies its trace with the dimension of the eigenspace. Linearity of
trace now gives the multiplicities $p$ and $q$.

Substitution into `spectralTate` gives `tateProduct` for the same additive
character and measure. The dimensions are those of the abstract involution
even when the parameter is square and its quadratic character is trivial.
Rewrite all three terms of the assumed spectral
epsilon quotient this way. The splitting weight is a product of complex
units. In each of the two formulas for `Outer.WhittakerFactors.weight`,
associativity separates the epsilon multiplier from this nonzero product.
