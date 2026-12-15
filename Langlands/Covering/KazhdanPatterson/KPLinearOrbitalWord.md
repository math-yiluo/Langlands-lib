# Normalization of linear word traces for orbital matching

Fix a number field $K$ with compact additive adelic quotient, rank $r+1$,
a finite set $V$ of finite places and bicontinuous completion identifications.
For an infinite kernel, ordinary completion tests $f_v$ at $V$, labels $d$,
level $t$ and a spherical Hecke word $l$ outside $V$, write $T(f)$ for
`kpLinearRestrictedWordTrace` on `kpLinearCompletionTests` with these data.

`kpLinearRestrictedWordTrace_prod_smul` proves that replacing $f_v$ by
$a_v f_v$ multiplies $T(f)$ by $\prod_{v\in V}a_v$ for arbitrary complex
scalars. Indeed, the completion pullbacks and the subgroup indicator in
the restricted test give this identity pointwise. Linearity of the Bochner
integral gives it for the integrated action. Compression to each cuspidal
closure and composition with the Hecke word preserve the scalar. Finally,
`operatorTrace_smul_any` and homogeneity of the infinite sum give the result
on the level selected by $d$ and $t$.

For $n>0$, rank greater than one, the first Mezo assumption and tame
complement, `kpLinearRestrictedWordTrace_orbital` specializes this formula to
$a_v$ given by `kpMatchedTraceScale` at Haar ratios $s_v$. The result is
`kpOrbitalWordScale` times $T(f)$, where this scale equals

$$
\frac{\prod_{v\in V}s_v}{(\sqrt{n^{[K:\mathbb Q]}})^{r+1}}.
$$

This follows from `kpMatchedTraceScale_product` and positivity of the
infinite power scale. The formula applies to the unscaled ordinary tests
from `kpLinearOrbitalWeight` and uses no restriction on repetitions in $l$.
