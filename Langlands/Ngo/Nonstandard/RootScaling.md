# Signed roots and denominators for paired groups

[Ngô, *Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), Definition 1.12.1 and §§1.12.4–6 (pp. 23–25), compares rational root lines and imposes a condition on both integral character lattices. [Halleck-Dubé, *The weighted fundamental lemma for non-split groups*](https://arxiv.org/abs/2611.26750v1), immediately after Definition 17.4 (pp. 172–173), uses the fact that the root scales are $p$-adic units in good characteristic. This module formulates a quantitative intermediate assertion in `Langlands.Ngo.Nonstandard`.

Write $f=\psi^*:X_{B,\mathbf Q}\to X_{A,\mathbf Q}$ for `Isogeny.pull` of the [paired data](../../Endoscopy/Nonstandard/PairedRootData.md). Roots in the following formulas denote their images in the rational character spaces. `ScalesRoot ψ i j q` means $q>0$ and $f(\beta_j)=q\alpha_i$. For $q=a/b$ in lowest terms with $b>0$, `RootScaleBounds ψ i j q` requires both implications for every natural number $n$,
$$
 n f(\beta_j)\in X_A \implies b\mid 2n,\qquad
 n f^{-1}(\alpha_i)\in X_B \implies |a|\mid 2n.
$$
`RootScalingStatement ψ` asks for a bijection $\sigma:I_B\to I_A$ of the full root index sets and scales $q_j$ satisfying these two predicates for $i=\sigma(j)$ and $q=q_j$. This treats signed roots individually. It allows $f$ to take a simple root to a negative multiple of a simple root.

## Derivation and application

On each root line there are exactly two opposite roots by reducedness and closure under negation. To see why integral reducedness applies, clear denominators in any rational dependence and use injectivity of rationalization on a free lattice. Exactly one of the two signs gives a positive scale. Applying the same rule to $f^{-1}$ gives the inverse bijection.

For the first implication, pair the integral character with $\alpha_i^\vee$. The result $2nq$ is an integer, so the reduced denominator divides $2n$. For the second, pair with $\beta_j^\vee$ and use $2n/q\in\mathbf Z$. Keeping the factor two avoids assuming primitive roots. For example, in type $A_1$ with a simply connected group, the root is twice a generator of the character lattice.

For $L_1=X_A$, $L_2=f X_B$ and $m_i=[L_i:L_1\cap L_2]$, take $n=m_2$ for the first implication and $n=m_1$ for the second. Thus outside the prime divisors of $2m_1m_2$ every scale is a unit at $p$. This explains how the two-index condition at odd primes enters the comparison of products of roots. The statement is purely rational and integral. It leaves passage to invariant rings and discriminant divisors separate.
