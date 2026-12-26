# Restricting the adjoint class along a field embedding

`SignDiscrepancyRestrictionStatement` compares the input of (2) in R. Kottwitz, *Sign changes in harmonic analysis on reductive groups* (1983), pp. 291–292. It is a derived step toward applying the product formula on p. 297 to local groups presented independently.

Let $F\to K\to M$ be a tower of fields with $K$ of characteristic zero and $M$ an algebraic closure of $K$. Take a field extension $\Omega/F$, an $F$-embedding $j:\Omega\to M$ and a continuous homomorphism $\varphi:\mathrm{Gal}(M/K)\to\mathrm{Aut}_F(\Omega)$ such that $\sigma j=j\varphi(\sigma)$. For $f:C_K\to D$, `signExtend` extends points along $j$, identifies $C(M)$ with $C_K(M)$ and applies $f$.

Suppose $G_K\cong H$. Take any quasi-split inner form data $d$ for $G$ and $c$ for $H$, with embeddings of their respective finite cover fields into $\Omega$ and $M$. Write $a_d,a_c$ for their adjoint discrepancies evaluated using these embeddings. There exist a $K$-isomorphism $i:(A_d)_K\to A_c$ of the corresponding adjoint groups and $b\in A_c(M)$ such that
$$
 a_c(\sigma)= b^{-1}i\bigl(j_* a_d(\varphi(\sigma))\bigr)\sigma(b)
$$
for all $\sigma$. The same $i,b$ work simultaneously for all automorphisms. This comparison is at the adjoint level, before taking the boundary or applying the central character.
