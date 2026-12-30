# The weight of an elliptic datum under a covering

`CoveringEndoscopicStatement` states the scalar comparison used to transport the proper endoscopic terms in the stable unipotent recursion. Its source is Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.4.5(4), pp. 808–809, applied in VII.4.6, pp. 809–810. We use the modified Tamagawa numbers of VII.4.1, pp. 795–796.

## One side of the comparison

`Side F` has a standard elliptic matrix datum with [global centre models](../Coefficient/Global.md) and the reductive and Cartan hypotheses of [the ordinary comparison](../Coefficient/Ordinary.md). The premise `ArthurKottwitzCoefficientStatement` from the coefficient theory gives the specialization of VI.5.1, p. 693, recalled on p. 809,

\[
 i(G,G')=\tau(G)\tau(G')^{-1}|\operatorname{Out}(G')|^{-1}.
\]

Here \(i\) is `mwCoefficient` and the rational Tamagawa factors come from the same Galois modules as the integral lattices. The surjection `r` from the characters of the endoscopic dual centre to those of the ambient dual centre is equivariant and agrees with evaluation on common central matrices. The assertion `ellipticCentreInclusion` is a conclusion obtained from ellipticity of the datum.

`j` realizes the integral dual of the invariant characters of the ambient group as a full discrete lattice. `embed` realizes the endoscopic lattice in the same measured space using the dual of [character pullback](CoveringEllipticLattice.md). The asserted equality of ranges implies equality of covolumes for this Haar measure. With \(\tau'(B)=\tau(B)/\operatorname{covol}(\mathcal A_{B,\mathbb Z})\), the statement gives nonvanishing of both modified numbers and

\[
 i(G,G')\tau'(G)^{-1}\tau'(G')=|\operatorname{Out}(G')|^{-1}.
\]

## Matched data

`Matched` requires two such realizations over the same field, an equivalence of the underlying outer groups as sets, and the factorizations of VII.4.2, pp. 796–798, used on p. 809. The auxiliary extensions have modified numbers \(H=\tau'(G')z\) and \(H_\star=\tau'(G'_\star)z\) with the same nonzero \(z=\tau'(C_1)\). The two ambient Haar measures can differ. The conclusion is nonvanishing of all four modified numbers and

\[
 i(G,G')\tau'(G)^{-1}H=i(G_\star,G'_\star)\tau'(G_\star)^{-1}H_\star.
\]

The correspondence of data, restriction maps, equivalence on outer groups and auxiliary extension factorizations remain inputs. The assertion concerns the weights only. It does not identify the transferred test functions.
