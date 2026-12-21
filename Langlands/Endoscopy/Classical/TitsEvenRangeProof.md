# Signed GL blocks for relative elements of type D

`Langlands.Endoscopy.ClassicalTits.Even.rangeStatement` proves
[`Even.RangeStatement`](TitsEvenAction.md). Fix fields $F\subseteq K$ of
characteristic different from two, $d\in F^\times$ and $r\in K$ with
$r^2=d$. For standard flags $s,t$ in rank $n=m+1$, a relative signed
permutation is determined by a signed map of their GL blocks and one
residual sign. The sign must vanish if there are no residual axes. The
proof works on the integral coordinate lattice and includes both parities.

## Passing to block coordinates

Number the axes from $0$ to $m$. For cuts $c$ write $L_c$ for the
nonnegative level of `BC.level .sp c`. Its value at $i$ is the number
of cuts strictly above $i$ (`Chart.level_count`), so it vanishes exactly
when $i\ge c.\mathrm{last}$. The Levi `Chart.plain d c` uses this level
with the type D coroots and the Galois action of [TitsEven](TitsEven.md).
Its positive Levi coroots are the vectors $e_i-e_j$ and $e_i+e_j$ with
$i<j$ that pair to zero with $L_c$.

Two changes enter the comparison with the original level.

* Changing the last sign preserves the positive type D system. It
  interchanges $e_i-e_m$ and $e_i+e_m$ for $i<m$ and fixes the remaining
  pairs (`Chart.reflect_positive`). Applying `turn s r` to the level
  for `cells s` gives exactly `level s r` on the lattice. Orthogonality
  of the signed action therefore transports the zero pairings.
* When $d$ is a square, $s$ has no wing and the last cut is $m$,
  `chartCuts s` adds a final GL block of width one. This increases
  every level by one (`Chart.finish_level`). Differences have unchanged
  pairing. Every sum of distinct axes already has positive pairing since
  at most one initial level vanishes. Thus the positive Levi system is
  unchanged (`Chart.finish_pos`). In all other cases `cells s` and
  `chartCuts s` agree.

The Galois action is trivial for square $d$. Otherwise it changes the last
sign. Commutation then means exactly that the underlying permutation fixes
$m$ (`Chart.galois_iff`). Necessity follows by testing the constant vector
of ones at the image of $m$, and sufficiency follows coordinate by
coordinate. In particular `turn s r` commutes with the Galois action.

Consequently `Chart.turn_relative` transports the Levi of `chartCuts s`
to the original level. Write $c=\mathrm{chartCuts}(s)$ and
$c'=\mathrm{chartCuts}(t)$. Since both turns are involutions,
`Chart.relative_iff` identifies relativity of $a$ with relativity of

$$u=\mathrm{turn}(t,r)\circ a\circ\mathrm{turn}(s,r)$$

between the two `plain` Levis for $c,c'$.

## Recovering the residual sign

Write $u(e_i)=\epsilon_i e_{p(i)}$ with $\epsilon_i\in\{1,-1\}$.
If $c.\mathrm{last}\le i<j$, the sum and difference of the two axes are
both positive Levi coroots. Their images give

$$\epsilon_i L_{c'}(p(i))\pm\epsilon_j L_{c'}(p(j))=0.$$

Hence both image levels vanish. Pairing the same images with the strictly
dominant vector $(n,n-1,\ldots,1)$ gives two strict inequalities by
`Coroot.height_pos`. Adding the inequalities gives
$2\epsilon_i(n-p(i))>0$, forcing $\epsilon_i=1$ (`Chart.pair`).
This treats each residual axis before $m$ by taking $j=m$ and proves
that the last axis also maps to a residual axis whenever there are at
least two.

If $m$ alone is residual, $d$ must be nonsquare by the rule for the split
singleton. Thus $p(m)=m$. Neither flag can have a wing, since a wing
supplies a square root in $F$. The target also has a residual last axis.
This proves `Chart.residual_image`, including the case $m=0$.

Let $z\in\mathbf Z/2$ be one precisely when $m$ is residual and its sign
is negative (`Chart.residualSign`). Let $R_z$ change the last sign by
$z$. It preserves the source level, positive system and Galois action.
Thus $v=u\circ R_z$ is still relative and every residual sign of $v$ is
positive.

## Reduction to type C and uniqueness

The type C positive Levi coroots for the same cuts consist of the type D
ones together with $e_i$ for each residual axis (`Chart.bc_pos`). The
preceding argument carries these additional coroots into the target system.
For the inverse, a target residual axis has residual preimage by
`Chart.residual_image` applied to the inverse. Its sign is the forward
sign at that preimage. This gives type C relativity of $v$
(`Chart.normalize`).

Conversely, a type C relative map carries type D Levi coroots into type D
Levi coroots. Indeed, a signed permutation carries a pair coroot to a
pair coroot up to sign, and positivity in type C excludes the negative
sign relative to the positive type D system (`Chart.maps_of_bc`). The
inverse gives equality. A type C block map fixes all residual axes, so it
also commutes with the Galois action when $d$ is nonsquare (`Chart.of_bc`).

For every admissible $z$, `Chart.corresponds_iff` identifies
`Corresponds B z u` with `BC.Corresponds B` for $u\circ R_z$. The
reflection leaves GL axes unchanged and cancels the prescribed residual
sign. Now [`BC.rangeStatement`](TitsBlocksProof.md) gives the unique
block map $B$ for $v$. The residual rule determines $z$ uniquely from
$u$ (`Chart.sign_eq`). Conversely, $B$ gives a unique $v$, and the
involutions $R_z$ and the two turns recover a unique $a$. The converse
transport argument proves its relativity.

## Parity

`Chart.block_parity_of_bc` sums the flip indicator of $v$ over the axes.
Each GL axis belongs to exactly one source interval read by a target
block $j$, and each residual contribution is zero. Interchanging the
sums counts the source interval with multiplicity equal to the target
width, giving $\sum_j B.\mathrm{sign}(j)\,c'.\mathrm{width}(j)$ in
$\mathbf Z/2$. This is `B.parity`. Each final reflection contributes
its bit (`Chart.parity_reflect`). Applying `flips_comp_parity` of
[TitsMatrixProof](TitsMatrixProof.md) to recover $u$ and then $a$ yields

$$|a.\mathrm{flips}|\equiv B.\mathrm{parity}+z+
  \mathrm{turnParity}(s,r)+\mathrm{turnParity}(t,r)\pmod{2}.$$

## Source and scope

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, `agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§1.7, pp. 23–24, specifies the Borel-pair condition on $w_T$ and allows
the determinant $-1$ component for even orthogonal groups. Appendix A.3,
pp. 140–142, gives the positive simple roots and the middle exchange
implementing the nonsplit action. The block classification here is a
coordinate deduction from these conventions and the Library's flag
model. Realization by rational matrices and conjugation on Levi charts
are separate assertions.
