# Fixed centres in unitary base change

Use the [standard embedding](UnitaryOneDatum.md) of Mok, arXiv v5,
(2.1.9) p. 9 and the dual action of (2.1.2) p. 8. Write $(x,y)$ for the
doubled image of the diagonal matrix with these entries. For every
quadratic extension $E/F$ and every such realization,
`UnitaryOneCentresStatement` asserts the following facts.

* Both dual groups are tori and each equals its centre. The fixed ambient
  centre $U$ consists of $(x,x)$ and the fixed endoscopic centre $V$ of
  $(1,1)$ and $(-1,-1)$.
* The conditions of [SimpleGeometry](SimpleTwist.md) hold. In particular
  $V=\kappa_G=U^0\cap Z(\widehat H)$, and the product of the endoscopic
  dual group and $U$ is the automorphism group, acting trivially in the
  outer quotient. The two indicated quotients are connected.
* A `GlobalData` with `UnitaryOneCoordinates` exists. Its projection is the
  identity of $\Gamma_F$. The ambient characters $\mathbb Z^2$ are generated
  by the two matrix entries $x,y$ and the endoscopic characters $\mathbb Z$
  by the first entry of $(x,x^{-1})$. Both actions have kernel $\Gamma_E$.
  Outside the kernel the action exchanges the two ambient generators
  and negates the endoscopic generator. The twist pulls $(m,n)$ back to
  $(-n,-m)$. In the split character lattice the image of $(m,n)$ has
  coordinate $m+n$.

The reason for the two fixed points is that exchange on the antidiagonal
is inversion. The sum coordinate comes from restriction to the diagonal.
This identifies the groups entering Mok (4.2.4)–(4.2.5) p. 89, where
$\iota=c(\kappa_G)^{-1}k\,|V/(V\cap U)|^{-1}|O|^{-1}$ and $O$ denotes
the outer image. This statement concerns the geometry and characters.

## Source

- `mok-1206-0882-v5`, arXiv v5, §2.1 pp. 7–9, (2.1.2), (2.1.9), and §4.2 pp. 89–90, (4.2.4)–(4.2.7), SHA-256
  `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
