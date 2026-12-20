# From a Levi decomposition to the restricted operator blocks

This is a derived restriction lemma for the paired operators in AGIKMS, pp. 24–25 and 30, in the setting of Remark D.2.2. It gives the `BlockResolution` used by `TableOperatorDetectionStatement` when the open subgroup $H$ meets every parabolic coset. The case of a parabolic contained in a proper identity subgroup has different geometry.

Use `Classification.ParabolicModel` with ambient group $G$, parabolic $P$, Levi coordinates $M$ and $G=PH$. For each occurrence $b$ let $\rho_b$ be the inducing representation and $O_b$ the operator data at a common lift, with normalized operator $R_b$ and paired extension $A_b$. Use the given half character to normalize induction before restricting the inducing representation to $Q=P\cap H$. Assume the full induced representations are admissible.

`LeviSections.Decomposition` supplies a finite resolution of each restricted inducing representation by $Q$-representations $\delta_{bk}$, with injective intertwiners $i_{bk}$ and maps $p_{bk}$ satisfying $\sum_k i_{bk}p_{bk}=1$. Write $j_{bk}$ for `includeSection`, which includes values by $i_{bk}$ and extends from $H$ to $G$. Each piece has an optional tag. Suppressing the indices $b,k$, require the following restrictions for each section $f$ induced from $\delta$ and each $h\in H$.

* On an untagged piece, $R_b(j f)(h)$ lies in the image of $i$ and $p A_b i=0$.
* For tag $d$, fix two inducing representations $\sigma_d,\tau_d$ of $Q$ on the same vector space, an intertwiner $T_d$ from the induction of $\sigma_d$ to that of $\tau_d$ and an equivalence $B_d$ from $\tau_d$ to $\sigma_d$. There is an equivalence $e$ of $\delta$ with $\sigma_d$ such that

$$
  e p A_b i = B_d e, \qquad
  R_b(j f)(h)=i\big(e^{-1}((T_d(\operatorname{Ind}(e) f))(h))\big).
$$

`LeviResolutionStatement` asserts that the full paired operators restricted to $H$ have a block resolution with common operators $\operatorname{Ind}(B_d)T_d$. The number of blocks of each tag and the occurrence of each tag agree with the inducing data. In the packet-table application the occurrences are those of the residual packet, even when multiple copies have the same support class.

The hypotheses separate the normalized operator on sections from the paired action on inducing vectors. The restriction of the normalized operator on $H$ is an analytic input, of the kind treated via Weyl integrals in `InducedDiagonalProof`. No assertion of that input, of unitarity or of a scalar value on the generic summand is made here.

## Source

* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, pp. 24–25 and 30, and Remark D.2.2, p. 182, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
