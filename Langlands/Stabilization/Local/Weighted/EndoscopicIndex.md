# The local endoscopic coefficient

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.1.10 (p. 217) and II.1.12 (pp. 229–231), attach a scalar to a relevant elliptic Levi datum and its ambient endoscopic datum. For $H=M,G$ write $Z_H=Z(\widehat H)$ and $Z'_H=Z(\widehat H')^{\Gamma_F}$. Put

$$c_H=[Z'_H: Z_H\cap Z'_H].$$

`centerIndex` is this relative index. `matrixCenterIndex` evaluates it for a matrix endoscopic datum using `Endoscopy.Data.center` and `Stabilization.Coefficient.fixedH`. Only the endoscopic center is required to be Galois-fixed in the definition of the intersection. `endoscopicFactor` is $c_M/c_G$ for elliptic ambient datum and zero otherwise. `matrixEndoscopicFactor` uses `EndoscopicDatum.IsElliptic` for this branch. The inputs are the two data, with the relation between them supplied by the application. The indices are finite in the elliptic situation of the source. Lean's relative index has value zero at infinite index.

For the identity Levi datum in the quasi-split inner setting, $c_M=1$, and the intersection in the ambient index is $Z(\widehat G)^{\Gamma_F}$. This recovers the reciprocal index of II.1.10.

## Quotient map

Use a common dual torus to write $M,M',G,G'$ for the four center subgroups $Z_M,Z'_M,Z_G,Z'_G$. The two intersections are $A=M\cap M'$ and $B=G\cap G'$. With $B\le A$ and $G'\le M'$, `centerQuotientMap` is induced by inclusion,

$$A/B\longrightarrow M'/G'.$$

This is the presentation of II.1.12(1) after the identification of its source by the intersections with the connected twist-fixed torus, as in the diagram on p. 231. The use of `subgroupOf` restricts a subgroup to the numerator of its quotient. The definition is available for any four subgroups of a commutative group. The group-theoretic identifications with the dual groups in MW are external to this construction.
