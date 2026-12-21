# Geometric fibres with an identity coordinate

Let $G$ and $H$ be group schemes over a number field $F$ and let $x\in G(F)$. The geometric class of $x$ indexes both rational conjugacy classes and adelic conjugacy classes. The latter are tested over $\mathbb A_F\otimes_F\bar F$, as in `Elliptic.AdelicClasses`.

`UnitFibreStatement` says that $x\mapsto(x,1)$ gives bijections of these two sets with the corresponding sets for $G\times H$. A representative of the new class must have second coordinate equal to the identity and first coordinate in the original class. These conditions suffice as well. The two bijections commute with the diagonal map on classes.

This is a product calculation for the indices in Kottwitz, *Stable trace formula: elliptic singular terms* (1986), proof of Theorem 9.6, pp. 394–395, especially (9.6.2) and (9.6.5). In the singular example with $G=H=SL_2$, it reduces the indices of the sum for $(t,1)$ to those for $t$. The calculation itself uses no regularity or ellipticity hypothesis.
