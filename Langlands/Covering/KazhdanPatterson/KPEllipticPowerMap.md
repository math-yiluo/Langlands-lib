# Lifting powers between elliptic central quotients

`kpEllipticPowerMap` proves `KPEllipticPowerMapStatement`. Let $F$ be a nonarchimedean local field of characteristic zero containing a primitive $n$th root of unity, with $r,n>0$. Use either sign convention for the Hilbert symbol $H$. Take the Steinberg cover with defect character specified by $H^{-1}$, determinant twist parameter $c$, and a local splitting topology as in the statement.

Let $T$ be the centralizer of a regular elliptic element of $G=\mathrm{GL}_r(F)$, and $L$ its inverse image in the cover $\widetilde G$ under the projection $p$. Set $W=T\cap Z(G)$ and $Z=L\cap Z(\widetilde G)$. There is a continuous homomorphism
$$
\varphi:T/W\longrightarrow L/Z,\qquad tW\longmapsto bZ\quad(p(b)=t^n).
$$
Its image has finite index $(n/C)^2$ for the character lift constant $C$. Every $b\in L$ that is good and projects to a regular semisimple element has class in the image.

## Derivation

The projection restricts to an open continuous surjection onto $T$ with kernel in $Z$. Scalar $n$th powers have central lifts by `scalarPowerLift_mem_center`, so `kpTorusPowerQuotient` gives the map and reduces its index to that of $T^n p(Z)$ in $T$.

The diagonal formula for the Steinberg cocycle and the determinant twist gives the torus pairing with parameter $c$. The Hilbert pairing is skew and has radical the $n$th powers for either sign. Thus `cover_mem_center_iff_scalarCenterExponent` identifies $p(Z)$ with the scalar powers of exponent `scalarCenterExponent n r c`. Apply `kpEllipticTorusIndex`.

For a good regular $b$, `kpGoodRegularSupport` gives $p(b)=p(z)x^n$ with $z$ central in the cover. Since $p(z)$ is scalar, $x$ commutes with $p(b)$. Regularity identifies this centralizer with $T$, so $x\in T$. Hence $p(b)\in T^n p(Z)$, which gives the required image membership.
