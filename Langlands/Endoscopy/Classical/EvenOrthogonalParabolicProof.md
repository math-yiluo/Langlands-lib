# Standard parabolics of the even orthogonal group

`Langlands.Endoscopy.EvenOrthogonal.parabolicStatement` proves
[`ParabolicStatement`](EvenOrthogonalParabolicStatement.md) by conjunction
introduction from six theorems on the same [flag model](EvenOrthogonalParabolic.md).
Let $F$ have characteristic zero, $d\in F^\times$ and $m\ge 0$. The group
$G$ acts on $m$ hyperbolic pairs and a binary plane of form $x^2-dy^2$.
Write $G^\circ$ for its determinant-one subgroup.

The extension rule comes from Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §§1.1–1.2, pp. 16–17. The antidiagonal pairing and the
middle swap $\epsilon$ appear in §A.3, pp. 140–141
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The source works over a local field. The comparisons here use the algebraic
formulas on field points for the specified flags.

## One stability test for both groups

[`pairNormalizerStatement`](EvenOrthogonalPairNormalizer.md) gives
$T=T^\circ\sqcup T^\circ\epsilon$ for the simultaneous normalizer of the
standard torus and Borel. It also detects $T^\circ$ by diagonality over
any extension containing a square root of $d$. The proof keeps the universe
of this extension independent of that of $F$.

By [`standardFlagStatement`](EvenOrthogonalStandardFlagProof.md) the selected
spaces form a totally isotropic flag, $B^\circ\le P^\circ$ and
$T^\circ\le M^\circ\le P^\circ$. Thus only the action of $\epsilon$ needs
testing. It flips the wing. If $l$ is the last common cut, or zero for no
cuts, the flip preserves $P^\circ$ exactly when there is no wing or $l=m$.
At $l=m$ erasing the wing preserves both connected groups.

[`parabolicComponentStatement`](EvenOrthogonalParabolicComponentProof.md)
gives $M\le P$ and applies this test on $P^\circ$ to both extensions.
In the stable case the two determinant fibres give

$$P=P^\circ T=P^\circ\sqcup P^\circ\epsilon,\qquad
  M=M^\circ T=M^\circ\sqcup M^\circ\epsilon.$$

Otherwise $P=P^\circ$ and $M=M^\circ$, and neither contains $\epsilon$.

## Levi products

Let $D$ be the product of GL groups for the successive common cut widths.
In the stable case put $q=m-l$. By [`blockLevi`](EvenOrthogonalBlockLevi.md),
`blockAction` gives

$$D\times\mathrm{SO}_{2(q+1)}^d(F)\simeq M^\circ,\qquad
  D\times\mathrm O_{2(q+1)}^d(F)\simeq M.$$

The paired GL actions have cancelling determinants. The full map preserves
the residual determinant and sends the residual reflection with identity
GL blocks to $\epsilon$.

For a wing specified by $r\in F$ with $r^2=d$,
[`wingLevi`](EvenOrthogonalWingLeviProof.md) appends the cut $m+1$.
The resulting GL product acts by `wingAction` and maps isomorphically to
$M^\circ$. When $l<m$ this also gives $M$. When $l=m$ the final GL block
has width one and describes the split binary special orthogonal factor,
while the full Levi retains the binary orthogonal factor above.

Finally [`binaryParabolic`](EvenOrthogonalBinaryParabolicProof.md) covers
$m=0$ for both discriminant classes. Here
$B^\circ=T^\circ=P^\circ=M^\circ=G^\circ$, every flag is stable and
$T=P=M=G$.
