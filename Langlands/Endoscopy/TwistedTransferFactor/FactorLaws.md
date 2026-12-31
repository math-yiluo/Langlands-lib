# Stable and rational laws of the corrected absolute factors

`FactorLawsStatement` derives the corrected geometric and rational change formulas from transport of the splitting and root data and a comparison of the pairing cycles. It includes the inverse source pairing for the prime factor, the two character laws on all regular pairs, and triviality of the twisting character on rational twisted stabilizers of matching points.

The geometric data quantified over in `FactorLawsStatement` carry the [torus correspondence](../TransferFactor/ToralRelativeStatements.md). `AlongOrbits` relates the terms and source data for the same datum. The rational law also requires the stated normalization tests.

## Hypotheses on matches

Use [geometric terms](GeometricTerms.md) over a nonarchimedean local field of characteristic zero with the local finiteness hypotheses for the discriminants. Fix [source data](OrbitChange.md) at each match $y=(\gamma_1,p)$. For another match $x=(\epsilon,q)$ with $\epsilon$ geometrically conjugate to $c\gamma_1$ for an auxiliary kernel point $c$, and $q$ geometrically twisted conjugate to $p$, `AlongOrbits` requires the following.

* The same splitting term is used at both points.
* There is a bijection of root orbits. Corresponding terms have the same type flag and dual norm, and an $F$-isomorphism of the coefficient fields carries the norm and the $a$-datum to their counterparts and identifies the characters.
* For some representative of $\operatorname{inv}(p,q)$ there is an `OrbitChange` comparing the cycles of $(x,y)$ with those of $(y,y)$.

These conditions express a choice of compatible data along the orbits. The statement does not provide these choices or establish transitivity of the third term.

## Formulas

Let $v=\langle\operatorname{inv}(p,q),\kappa_p\rangle$ in the coordinates at $y$. Write $m'(v)=v^{-1}$ and $m_D(v)=v$. Under transitivity the [relative product](Absolute.md) without the discriminant at $(x,y)$ is $\lambda_n(c)^{-1}m_n(v)$ for either convention $n$ and any representative of the invariant. A [raw factor](Raw.md) satisfies
$$
\Delta_n(\epsilon,q)=\lambda_n(c)^{-1}m_n(v)\,\Delta_n(\gamma_1,p).
$$
Here one starts at a match and takes regular $\epsilon,q$ as above. In particular
$$
\Delta'(\gamma_1,q)=\langle\operatorname{inv}(p,q),\kappa_p\rangle^{-1}\Delta'(\gamma_1,p).
$$

With the additional [abelian comparison and torus normalization](SourcePairing.md) at each match, $q=h^{-1}p\alpha(h)$ for $h\in G(F)$ gives the multiplier $\lambda_n(c)^{-1}\omega_n(h)$ on all regular pairs, including zeros outside the matching locus. This includes stable invariance in the auxiliary variable at $c=h=1$ and the kernel character law at $h=1$. For the affine models and matching choices of characters it also gives `Transfer.FactorLaw` for the absolute factor without the discriminant. At any match, if $h$ fixes $p$ then $\omega_n(h)=1$.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.4 pp. 45–46 Lemma 4.4.C and §5.1 pp. 51–57 Lemmas 5.1.B and 5.1.C and Theorem 5.1.D.
- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §§5.3–5.4 pp. 13–15 on the two corrected products, the two choices of characters and the corrected Theorem 5.1.D(1).
