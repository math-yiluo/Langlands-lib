# From the four-term identity to normalized group cocycles

The formulas are those of Fintzen–Kaletha, arXiv:2611.31396v1, Appendix A.3, Lemmas A.3.1 and A.3.3(2), pp. 77–78, and the cochain of Lemma A.8.6(1), p. 93. The module takes `MaslovIdentities` (Proposition A.2.5, p. 76) as an explicit hypothesis. The ambient space is finite dimensional with alternating nondegenerate pairing $\eta$ over a field of characteristic different from two.

## The two cocycles

For a Lagrangian $L$, `relativeCocycle` takes $(g,h)$ to $z_L(g,h)=\tau(L,gL,ghL)$. The four-term identity rearranges to
\[
\tau(A,C,D)+\tau(A,B,C)=\tau(B,C,D)+\tau(A,B,D).
\]
Apply this with $(L,gL,ghL,ghjL)$ and use isometry invariance on the first term on the right. This gives $z_L(gh,j)+z_L(g,h)=z_L(h,j)+z_L(g,hj)$. Vanishing with repeated arguments gives the normalization at $(1,1)$. The target is `CentralTwoCocycle` for the trivial action on `Multiplicative (QW k)`, so multiplication of coefficients denotes addition of classes.

`graphCocycle` pulls this construction back along the action on the second factor of $(-\eta)\oplus\eta$, with the diagonal as base Lagrangian. The pullback calculation in `MaslovOrbit` identifies its value with $z(g,h)=\tau(\Gamma_1,\Gamma_g,\Gamma_{gh})$.

## Comparing the base Lagrangians

`comparisonIndex` takes the ordered quadrilateral $(L,M,gM,gL)$. Write $b(g)$ for this class. Apply the displayed four-term equation to $(L,M,gM,ghM)$, $(L,gL,gM,ghM)$ and $(L,gL,ghM,ghL)$. Using the transposition sign and translating two triangles back by $g^{-1}$ gives
\[
z_M(g,h)+b(gh)=b(g)+b(h)+z_L(g,h).
\]
This calculation explains the positive cochain in the map from the extension based at $M$ to that based at $L$.

On the doubled space take $L\oplus L$ and $\Gamma_1$ as the two base Lagrangians and use the second-factor action. The product is Lagrangian by testing each axis. The four vertices now give `graphComparison`, the class $b_L(g)=\tau(L\oplus L,\Gamma_1,\Gamma_g,L\oplus gL)$. Orthogonal additivity and vanishing on $(L,L,L)$ identify the product-based cocycle with $z_L$. Thus `graphComparison_coboundary` gives the same equation with $z$ in place of $z_M$. The calculation takes place in the full Witt group, before reduction by an ideal. It makes no assertion of uniqueness of an extension isomorphism.
