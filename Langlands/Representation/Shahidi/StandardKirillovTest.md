# Whittaker evaluation by a standard mirabolic test

Let $\pi$ be irreducible supercuspidal of rank $n+1$ and let $\ell$ be a nonzero Whittaker functional for $\psi$. Write $J_j$ for `standardKirillovLevel`, the principal subgroup in rank $n$, with the whole trivial group for $n=0$. Its image $O_j$ in $N_n\backslash G_n$ is `standardKirillovOrbit`. The upper-left inclusion $\iota$ carries $J_j$ into the principal subgroup of level $j$ in rank $n+1$.

For $-j\leq \operatorname{cond}(\psi)$, `exists_standardKirillovVector` realizes any prescribed value of $\ell(\pi(\iota(k))w)$ for all $k\in J_j$, with vanishing off the preimage of $O_j$. This follows from `exists_equalRankKirillovVector` applied after the reflection by inverse transpose and the long Weyl element. Reflection preserves the level subgroup and exchanges the two inclusions. The additive character changes sign, preserving its conductor. For $n=0$ the construction just rescales a vector on which $\ell$ is nonzero.

Suppose $\pi$ is smooth and an invariant positive form $b$ satisfies `IsStandardKirillovPairingNormalized` with a Borel measure $\nu$ positive on nonempty open sets and finite on compact sets. The open compact orbit has finite positive mass. With prescribed value $\nu(O_j)^{-1}$, the product of Whittaker coefficients for any $\iota(J_j)$-fixed $v$ and this test vector $w$ equals

$$
\ell(v)\,\nu(O_j)^{-1}\mathbf 1_{O_j}.
$$

Integration gives $b(w,v)=\ell(v)$. Thus `exists_standardKirillovTest` supplies a smooth dual vector agreeing with Whittaker evaluation on that fixed space, together with the value and support of its defining test. These are derived identities for replacing the smaller functional in the adjacent-rank comparison.
