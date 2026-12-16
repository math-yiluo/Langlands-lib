# Weyl factors at tame powers with aligned torsion part

The discriminant calculation at the end of the proof of Corollary 1 in P. Mezo, *Matching of weighted orbital integrals for metaplectic correspondences*, pp. 485–486, has a formulation independent of the block coordinates. Over a nonarchimedean local field $F$ of residue characteristic $p$, `HasAlignedTorsionPart n g` means that $g$ has a topological Jordan decomposition $g=su$ at $p$ with $s\in F[s^n]$. If $n$ is prime to $p$ and $g^n$ is regular semisimple, `HasAlignedTorsionPart.weyl_eq` proves

$$
 |D(g^n)|_F^{1/2} = |D(g)|_F^{1/2}.
$$

The proof computes the product over ordered pairs of distinct indices after diagonalizing $g$ in the splitting field of the characteristic polynomial of $g^n$. Write $m$ for a positive prime-to-$p$ exponent of $s$ and $q=p^{\varphi(m)}$. The powers $g^{q^j}$ converge to $s$. In the same basis the limit is therefore diagonal and each diagonal entry $d_i$ of $g$ satisfies $d_i^{q^j}\to t_i$, where $t_i$ is the corresponding entry of $s$. Evaluating the polynomial recovery identity in this basis proves that $t_i^n=t_j^n$ implies $t_i=t_j$.

If $t_i=t_j$, the powers of $d_i/d_j$ converge to one along this sequence. The coprime power estimate of `KPCoprimePowerDiscriminant` preserves the norm of the difference from one. If $t_i\ne t_j$, the limits are distinct $m$-th roots of unity both before and after taking the $n$-th power. The separation lemma `kpTorsionRootSeparation` gives norm one for both factors because $m$ has norm one. Multiplying these equalities and converting the norm on the extension back to the residue-normalized absolute value on $F$ gives the result.
