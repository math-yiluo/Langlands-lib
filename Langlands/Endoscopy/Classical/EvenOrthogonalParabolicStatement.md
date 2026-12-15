# Components and Levi products of standard even orthogonal parabolics

`Langlands.Endoscopy.EvenOrthogonal.ParabolicStatement` is the conjunction of
six targets using [EvenOrthogonalParabolic](EvenOrthogonalParabolic.md).
This module states the results and tests their specialization. It supplies
no proof of any of the six targets. All concern field points for any field
$F$ of characteristic zero, $d\in F^\times$ and $n=m+1\ge1$. The splitting
field used for a matrix comparison may live in a separate universe.

The source is Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§§1.1–1.2, pp. 16–17 and §A.3, pp. 140–141. The authors take a local
field. Here only the algebraic formulas are used. The criteria and products
for individual flags are derived comparisons with their definitions. There
is no claim about classification of all parabolic group schemes, root vectors,
measures, or a construction of the unipotent radical.

## Normalizer, flags and stability

`TwoComponents H H₀` asks for $H\cap G^\circ=H_0$, membership of $\epsilon$
in $H$ and the membership formula for $H_0\cup H_0\epsilon$. Since
$\det\epsilon=-1$ in characteristic zero, these are disjoint and are the
two determinant fibres, in agreement with
[ComponentStatement](EvenOrthogonalStatement.md).

* `PairNormalizerStatement` applies `TwoComponents` to the simultaneous
  normalizer $T$ of the torus and Borel and the torus $T^\circ$ itself.
  It also identifies $T^\circ$ inside the full group by diagonality of
  `sourceMatrix r` over **any** extension $K/F$ with $r^2=d$. The two
  opposite flags cut out the hyperbolic axes, leaving SO on the middle
  plane. In §A.3 coordinates $(x+ry,x-ry)$ that SO is diagonal. Conversely
  a diagonal isometry scales dual axes reciprocally, so it has determinant
  one. The normalizer formula realizes $T/T^\circ=G/G^\circ$ on p. 17.
  In split coordinates a signed permutation preserving the positive roots
  $e_i\pm e_j$ for $i<j$ can only change the sign of the last coordinate.
  The middle swap represents that change. For the nonsplit model the same
  swap is rational under the descent on p. 141.
* `StandardFlagStatement` asks for total isotropy and inclusion comparability
  of the selected spaces, $B^\circ\le P^\circ$ and $T^\circ\le M^\circ$.
  These inclusions are standardness and semi-standardness in §1.2.
  Conjugating both groups by $\epsilon$ must give the corresponding groups
  for `flip`. Write $l$ for the last common cut, zero if there are none.
  The two connected parabolics coincide exactly when no wing is specified
  or $l=m$. At $l=m$ both connected groups must agree with their versions
  for `eraseWing`. Indeed the opposite flags separately have binary
  orthogonal quotients at that step, with determinant-one actions fixing
  both lines in each quotient. For a wing with $l<m$, interchange one
  unused left axis with the chosen middle axis and simultaneously exchange
  their paired right axes in the split basis. This determinant-one isometry
  fixes the earlier spaces and preserves the chosen plane while moving the
  other. It accounts for the strict inequality in this case.
* `ParabolicComponentStatement` requires stability under $T$ to be
  equivalent both to normalization of $P^\circ$ by $\epsilon$ and to the
  criterion above. The torus is already in $P^\circ$. Always $M\le P$.
  In the stable case $T$ must also normalize $M^\circ$, and the statement
  requires both exact products and both `TwoComponents` descriptions,

  $$P=P^\circ T=P^\circ\sqcup P^\circ\epsilon,\qquad
    M=M^\circ T=M^\circ\sqcup M^\circ\epsilon.$$

  In the unstable case the target requires $P=P^\circ$ and $M=M^\circ$,
  with $\epsilon$ in neither. The criterion concerns $P^\circ$ even for
  the definition of $M$.

## Block isomorphisms

Let $D$ denote `c.Blocks F` for the common cuts $c$ and put $q=m-l$.
Every equivalence below is required to act on **all vectors** by its given
formula. This specifies the maps into $G$ under the subgroup inclusions.

* `BlockLeviStatement` assumes no wing or $l=m$. It requires
  $D\times\mathrm{SO}_{2(q+1)}^d\simeq M^\circ$ and
  $D\times\mathrm O_{2(q+1)}^d\simeq M$ by `blockAction`. The two
  orthogonal factors use the same $d$ as the original group. The full
  map must preserve the determinant of the last factor and send its
  reflection, with identity GL blocks, to the ambient $\epsilon$.
  These requirements reflect cancellation of the determinants of each
  GL block and its inverse transpose. At the final common cut the
  residual dimension is two, including when the plane is anisotropic.
* `WingLeviStatement` takes a specified $r\in F$ with $r^2=d$. Append
  endpoint $m+1$ to the common cuts. The resulting GL product, with
  final width $m+1-l$, must map isomorphically to $M^\circ$ by `wingAction`.
  For $l<m$ it must give $M$ by the same formula. There is no residual
  orthogonal space here. At $l=m$ the last GL₁ instead parametrizes SO₂,
  with the extended Levi described by `BlockLeviStatement`. Negating $r$
  interchanges the last paired axes. These formulas use the inverse
  transpose in dual bases exactly because the Gram matrix pairs the two
  blocks perfectly and each is totally isotropic.

## Low ranks and the Lean tests

`BinaryParabolicStatement` treats $m=0$ for both discriminant classes.
There are no positive common cuts. The Borel, torus, $P^\circ$ and
$M^\circ$ all equal SO₂, while $T,P,M$ all equal O₂. Stability always
holds. A split SO₂ preserves both isotropic lines individually even
though $\epsilon$ interchanges them and acts on the torus by inversion
as in [BinaryStatement](EvenOrthogonalStatement.md). For a nonsplit
plane no rational wing can be entered. No simple roots are needed in
this rank.

In the split rank-two case the two end nodes already occur separately
(type $D_2=A_1\times A_1$). The `SplitFour` examples use $F=\mathbb C$,
$m=1$, $d=1$, $r=1$. The two width computations are unconditional. The
remaining Lean terms specialize the indicated targets as hypotheses.

| Flag | Cuts and block widths | Consequences tested |
|---|---|---|
| `plane` | `noCuts`, then endpoint 2 of width 2 | Conjugation sends the stabilizer to the distinct flipped stabilizer. Both extensions retain their connected groups. The map onto $M$ is `noCuts.wingAction root` from the single GL₂ block. |
| `linePlane` | `lineCut` at 1 of width 1, plus the redundant plane | Removing the plane preserves $P^\circ$. Stability gives both component formulas. The equivalence from the GL₁ block times O₂ takes the binary reflection to the ambient reflection. |

For example the first product is extracted from
`(w ℂ 1 1 noCuts root).2` using $0<1$, where `w : WingLeviStatement.{0}`.
The second uses `(b ℂ 1 1 linePlane (.inr hl)).2` with
`b : BlockLeviStatement.{0}` and `hl : linePlane.cuts.last = 1`.
