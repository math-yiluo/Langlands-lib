# Hyperspecial volumes on a central product

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§2.4 and 4.4,
pp. 124 and 144–146, uses Haar measures of hyperspecial mass one and a
comparison of quotient measures. `CongruenceProductStatement` gives the
ambient group part of that comparison in terms of integral models.

Write $G,Z,H$ for second countable Hausdorff topological groups, with Borel
Haar measures $dg,dz,dh$, the last two σ-finite. For each group take the
following data (`SmoothReduction`).

* A compact open subgroup $P_0$ of mass one and a reduction homomorphism
  to a residue group $D$, with open kernel $P_1$.
* For an ideal $I$ in a commutative ring $R$ complete and separated for
  the $I$-adic filtration, a formally smooth $R$-algebra $A$. Identify
  $P_0$ and $D$ as sets with the points of $A$ in $R$ and $R/I$, so that
  reduction is composition with $R\to R/I$.

The three residue groups are the rational points of affine group schemes
$G_0,Z_0,H_0$ over a finite field $k$, with $Z_0,H_0$ smooth and connected.
Assume a Frobenius-equivariant surjection with finite kernel from
$Z_0(K)\times H_0(K)$ onto $G_0(K)$ for an algebraically closed extension
$K/k$. The coordinate identifications above suffice. No identification of
$k$ with $R/I$ is used separately.

Suppose a continuous homomorphism $f:Z\times H\to G$ sends the first
congruence subgroups into the first congruence subgroup. For each point
of the latter, suppose the integral fiber has coordinates in a formally
étale $R$-algebra. A specified $R/I$-point of this algebra singles out
exactly the pairs reducing to the identity (`EtaleProductFibers`). These
are geometric input data on the map, as would arise from the fiber of an
étale central product. The statement does not construct such a model.

Then $f$ is bijective on the first congruence subgroups. For all open
subgroups $U,V$ of $Z,H$ respectively contained in the first congruence
subgroups, $f(U\times V)$ is compact open and
$$dg(f(U\times V))=dz(U)\,dh(V).$$

## Sources

* J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*,
  `waldspurger-2009-twisted-weighted-fl`, SHA-256
  `dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`,
  §§2.4 and 4.4, pp. 124 and 144–146.
* J.-L. Waldspurger, *L’endoscopie tordue n’est pas si tordue, intégrales
  orbitales*, `waldspurger-endoscopie-tordue-2006-manuscript`, SHA-256
  `5d4b25c8b67140aad537efaba3fe509b842ea381c4c9d428f63560ac68a3daae`,
  §3.10, pp. 39–40.
