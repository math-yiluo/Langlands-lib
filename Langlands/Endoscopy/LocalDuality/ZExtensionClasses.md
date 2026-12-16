# A z-extension and torsion coinvariants

`ZExtensionClassesStatement` assumes `TorusFundamentalStatement`. Over any
field $F$ with separable closure $K$, for a z-extension
$1\to Z\to H\xrightarrow{p}G\to 1$, the assertion is injectivity of
$$
   (\pi_1(H)_\Gamma)_{\mathrm{tors}}
      \xrightarrow{p_*} (\pi_1(G)_\Gamma)_{\mathrm{tors}},
   \qquad \Gamma=\operatorname{Gal}(K/F).
$$
The map is `reductiveClassesMap` of the given projection. No surjectivity on
torsion is asserted.

This is an integral version of the injectivity used for the bottom row of
the z-extension diagram on p. 370 in Kottwitz, *Stable trace formula:
elliptic singular terms* (1986), proof of Theorem 1.2. That section assumes
characteristic zero. The formulation here comes from
`AlgebraicFundamentalGroup.centralTorusFundamentalExactness` and the
permutation lattice of the induced torus $Z$.

Indeed the kernel after taking coinvariants is the image of
$\pi_1(Z)_\Gamma$. The premise identifies $\pi_1(Z)$ with the cocharacter
lattice, which has a permutation basis dual to the given character basis
after transport to $K$. Its coinvariants are free on the orbits. For a common
finite quotient through which the actions factor, summation over that
quotient detects these orbit classes, since an orbit representative maps to
the sum over its orbit multiplied by its stabilizer order. A class mapping
to torsion in $\pi_1(H)_\Gamma$ consequently has zero orbit coefficients,
by injectivity of $\pi_1(Z)\to\pi_1(H)$ before taking coinvariants. This
explains the proposed reduction to the lattice statement.
