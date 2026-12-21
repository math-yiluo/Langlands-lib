# Levi descent of the global coefficient

`CoefficientLeviDescentStatement` is the proposition of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue II*, VI.6.2, printed p. 706. It uses the [coefficients](Global.md) of two elliptic data over the same number field, in the order $(\widetilde G,G')$, $(\widetilde M,M')$. Both ambient matrix models are reductive and both endoscopic duals have [diagonal Cartans](Outer.md).

## The Levi hypothesis on the dual centres

`LeviCentreRestriction` asks for a Galois-equivariant surjection of character modules with a finite basis of its kernel permuted by Galois. The statement imposes this hypothesis on each of the two pairs
\[
 X^*(Z(\widehat M))\longrightarrow X^*(Z(\widehat G)),\qquad
 X^*(Z(\widehat {M'}))\longrightarrow X^*(Z(\widehat {G'})).
\]
This isolates the part of the Levi inclusions used in the coefficient identity. To see its origin, take a based dual root datum with torus character lattice $X$, simple roots $\Delta$ and standard Levi subset $I\subseteq\Delta$ stable under Galois. The map on the left is represented by $X/\mathbb Z I\to X/\mathbb Z\Delta$. Its kernel has the images of $\Delta\setminus I$ as a permuted basis. The same description applies on the endoscopic side. The Lean statement applies whenever these two module conditions hold. It does not require an identification of the ambient and Levi matrix spaces.

As in the localization argument of VI.6.1 p. 705, the two centre inclusions have quotients with permutation character lattices. `CoefficientLeviDescentStatement` asserts equality of the [localization kernel](Centre.md) orders for each pair, and therefore $k(G,G')=k(M,M')$. No equality of cohomology orders is assumed.

## The two ratios

Write $b_G=[Z(\widehat {G'})^\Gamma:Z(\widehat {G'})^\Gamma\cap Z(\widehat G)^\Gamma]$, $\bar a_G=[\mathrm{Aut}_{\widehat G}(G'):\widehat {G'} Z(\widehat G)^\Gamma]$, and $j_G=j(\widetilde G)$. Use the same conventions with $M$ in place of $G$. The two Levi factors of VI.4.4 p. 686 and VI.6.2 p. 706 are
\[
 i_{\widetilde M'}=b_G^{-1} b_M,\qquad
 i'_{\widetilde M'}=j_G^{-1} j_M b_G^{-1} b_M.
\]
The statement asserts positivity of both, and
\[
 i(\widetilde G,G')\,(i'_{\widetilde M'})^{-1}\,i(\widetilde M,M')^{-1}
 =\bar a_G^{-1}\bar a_M.
\]
The signs here follow the proposition on p. 706. In the [rewritten coefficient](Comparison.md) the factors are $j_G^{-1}\bar a_G^{-1}k(G,G')b_G^{-1}$. Thus the quotient of the two coefficients contains $i'_{\widetilde M'}$ to the first power. The intermediate display on p. 707 drops the determinant and writes the inverse of the unadjusted Levi factor. Keeping the determinants until the final cancellation gives the stated formula.
