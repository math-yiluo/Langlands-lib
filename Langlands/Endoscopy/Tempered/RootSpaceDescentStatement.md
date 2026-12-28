# Equivariant generators of geometric root lines

`RootSpaceDescentStatement` supplies a choice of generators for the comparison of forms on the root spaces in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, arXiv:2410.13504v3, Appendix D.3, pp. 185 and 187. It is a linear algebra consequence of spanning by rational vectors and the internal direct sum of weight spaces.

Let $K/F$ be a field extension and $R$ a finite set of nonzero characters in an abelian group $X$, stable under negation and the action $\rho$ of $\operatorname{Aut}_F K$. Let $V$ be an internal direct sum of $K$-subspaces $U_\alpha$ indexed by $X$, each of dimension one for $\alpha\in R$. For every $\sigma$ take an additive automorphism $\tau_\sigma$ of $V$ taking $U_\alpha$ into $U_{\rho(\sigma)\alpha}$ on $R$.

Suppose an $F$-linear map from a finite dimensional space $W$ has pointwise fixed image whose $K$-span is exactly $\sum_{\alpha\in R}U_\alpha$. Then $|R|\leq\dim_F W$. There is a family $E:X\to V$ with $E_\alpha\in U_\alpha$ nonzero and $E_{\rho(\sigma)\alpha}=\tau_\sigma E_\alpha$ for $\alpha\in R$. The $K$-span of these generators on $R$ equals that of the given image. The map from $W$ may have a kernel, so the result gives only a lower dimension bound.
