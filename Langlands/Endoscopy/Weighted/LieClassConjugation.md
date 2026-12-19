# Adjoint permutation and cancellation of rational Lie classes

Fix a [Lie orbit factor](LieOrbitFactor.md) at $x$. Let $S$ be the
geometric group, with centre fixing $x$. Take any family $p_i$ of
[representatives](SimplyConnectedOrbits.md) for the $S^\Gamma$-orbits on
$(S\cdot x)^\Gamma$. For $t\in S$ lifting a rational adjoint element,
`LieOrbitFactor.classPermutation` gives a permutation $\pi_t$ determined by
\[
   t\cdot p_i\in S^\Gamma\cdot p_{\pi_t(i)}.
\]
The permutation itself requires no finiteness assumption.
`factor_permutation` proves
$\Delta(p_{\pi_t(i)})=\chi_{\mathrm{ad}}(t)\Delta(p_i)$.
If $\chi_{\mathrm{ad}}(t)\ne1$, the index set is finite and the family
$J_i$ is unchanged by this transport, then `sum_zero` gives
$\sum_i\Delta(p_i)J_i=0$.

For the [weighted Lie sum](StableMeasure.md), `LieSumData.term` is the
individual discriminant-normalized weighted integral with the specified
quotient measure, vertices, real measure and lattice unit.
`LieSumData.value_zero` applies cancellation with $p_i=f(X_i)$ where
$X_i$ is the point in that very integral and $f$ realizes it in the
geometric action space. In particular, for the refined family one may use
$X_i=a^{-1}X_{\rm SC}a$ throughout. The theorem needs the stated orbit
representative property and invariance of the individual integrals under
transport. It separates those conditions from cancellation by the character
in J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4,
(6) and p. 155 (`waldspurger-2009-twisted-weighted-fl`).

## Proof

The central Galois defect of $t$ makes $t^{-1}a t$ rational for rational
$a$. Translation by $t$ preserves rationality on the orbit of $x$ by the
transporter calculation. Choose the index of the translated representative
by coverage. Translating back conjugates a rational transporter by $t$,
which still gives a rational transporter, so separation of the representatives
proves the inverse law. Equality of rational classes gives equality of the
stabilizer cohomology invariants and hence of the factors. Apply this to
the translated representative and then use adjoint equivariance. Finally,
reindexing the finite sum gives its equality with its multiple by
$\chi_{\mathrm{ad}}(t)$. Subtract and cancel the nonzero scalar difference.
