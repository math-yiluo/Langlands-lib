# Right derivatives under a nilradical integral

The differentiation step is motivated by Harish-Chandra, *Harmonic analysis
on real reductive groups I*, J. Funct. Anal. 19 (1975), Corollary 2 of
Lemma 10.2, printed p. 131, and §16, pp. 144–145.

For $g_n=nm\exp Y$, `hasDerivAt_integral_nilradicalTranslate` differentiates
$\int_N f(g_n\exp(sX))\,dn$ at $s=t$. Assume the derivative of the integrand
is $f'(g_n\exp(sX))$ and that both functions are continuous with rapid
spherical decay. The translating exponentials for $s\in[t-1,t+1]$ form a
compact set. `RapidXiDecay.compact_bound` compares both integrands there with
constant multiples of a single integrable weight at $g_n$, supplied by
`exists_integrable_line_weight` under the spherical estimate. The dominated
derivative theorem now applies.

`integral_nilradicalTranslate_mul` absorbs a right factor $a\in N$ by the
substitution $n\mapsto n(zaz^{-1})$ for $z=m\exp Y$. The Levi subgroup
normalizes $N$, and `isMulRightInvariant_nilradical` gives right invariance
for the chosen Haar measure. For a split direction $H$,
`nilradicalTranslate_add_smul` uses the exponential addition law on the
split part to absorb $\exp(tH)$ by replacing $Y$ with $Y+tH$.
