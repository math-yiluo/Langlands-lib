# The dual quotient and the two normalization constants

`Tower.ReflectionStatement` joins three assertions over nonarchimedean
fields. The action in the first two is the dual of the action on the
pullback of the target nilradical modulo its overlap with the source
nilradical, in the block models of `ReflectionQuotient`. The subspace
$U$ in the middle block can vary subject to the displayed stability
conditions. No positive lower bound on a block dimension is required.

## Equivariant decompositions

`SplitsAs` asks for a complex linear equivalence intertwining every
element of $W_F\times\mathrm{SL}_2$. The first summand is the space of
induced sections of the rectangular representation
$P\mapsto X(x)P Y(x)^{-1}$ over $E$. The second is the coordinate space
of the specified representation over $F$.

* `IsometryGrades` uses $E=F$. The residual standard representation
  preserves the form $q$ and has the specified determinant character,
  allowing the discriminant action. The second summand is `squareL`
  with transpose sign $-q.\varepsilon$. An alternating form on the dual
  residual space gives the symmetric square for odd special orthogonal
  groups. A symmetric form gives the exterior square for symplectic and
  even special orthogonal groups.
* `UnitaryGrades` uses a quadratic extension and a lift outside its Weil
  subgroup. The residual section must restrict to $Y$ on the subgroup.
  The second summand is `asaiL` with sign $-(-1)^{n+1}$ for residual
  dimension $n$. This gives Asai plus for even $n+2k$ and Asai minus
  for odd $n+2k$.

## Fields and coefficient

`ReflectionConstants` compares any two sets of internal roots. Their
lists of inverted rank-one fields with measures agree. For the diagram
field $D$, the Weyl constant is $b=\lambda(D/F)^e$. With $N_0$ the
family's residual standard dimension, $e$ is zero in the split cases,
$k$ in outer type D, $kN_0+k(k-1)/2$ for even unitary groups and
$kN_0+k(k+1)/2$ for odd unitary groups.

The coefficient assertion allows any pure parameter $R$ and assumes
`Regular` for each graded pair. It uses $c=\lambda(E/F)^{\dim(X\otimes
Y^\vee)}$ before induction, where $E=D$ for unitary groups and $E=F$
otherwise. At $s=vz$ for nonzero $v$, the coefficient is $c/b$ times
the gamma functions of `grade` and `second` at $s$. Their weights give
the ordinary spectral arguments $s$ and $2s$ respectively.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§§1.7–1.8 pp. 25–26, §2.2 pp. 39–40, §6.5.1 Steps 1–3 and A.5
pp. 147–148. These assertions express the quotient, the classical
factors and their behavior under residual refinement in the block and
spectral conventions of the Library.
