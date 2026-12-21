# The fixed Levi in the splitting formula

`SplittingTransferStatement` is the tensor identity used after the change of
endoscopic indices in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VII.2.4 (3)–(9), pp. 783–786. It treats one ambient
Levi $\tilde M$ at a time, before multiplying by its Weyl group ratio.

## Two linear maps

* `splittingPush p T` sends a family supported at $x$ with value $d$ to the
  family supported at $p(x)$ with value $T(d)$. By linear extension the
  value at a given class sums over its fibre.
* `splittingContract r I` sends $k\otimes d$ to $r(k) I(d)$. It evaluates
  the first factor at the weighted unit and induces the second. This gives a
  map on the tensor itself, independent of the expansion in VII.2.3 (1),
  (3) or (4).

## Indices and hypotheses

Fix sets of places $V\subseteq S$. The spaces `U` and `V` in Lean represent
respectively the distributions on $S\setminus V$ and on $V$ for $\tilde M$,
including the measure convention of p. 780. `A` is the corresponding target
for $\tilde G$ at $V$. The primed spaces have the same roles on the
endoscopic side. `ModuleCat` bundles complex vector spaces. All maps are
complex linear.

The indices $j$ represent data $\mathbf M'$ unramified outside $S$, and
`good j` restricts to those unramified outside $V$. For each good index,
`s : S j` ranges over the contributing central parameters in (3). The two
weights $a_j,b_{js}$ represent $i(\tilde M,\tilde M')$ and
$i_{\tilde M'}(\tilde G,\tilde G'(\tilde s))$. Both index families are finite
in this identity. The statement permits arbitrary sets of stable classes,
using finitely supported coefficient families, for example on a fixed finite
fibre over an ambient class. It does not assert geometric finiteness.

For a good index, the square on p. 784 has sides
\[
 M'_j\xrightarrow{p'_{js}}G'_{js}\xrightarrow{q'_{js}}G,\qquad
 M'_j\xrightarrow{q_j}M\xrightarrow{p}G.
\]
The letters here denote **class sets**. The composites agree by hypothesis.
Transfer $H_{js}$ after induction $I'_{js}$ agrees with induction $I$ after
transfer $L_j$ at $V$. On the omitted places transfer $T_j$ satisfies
\[
 r\circ T_j=\sum_s b_{js}\sigma_{js}
\]
for a good index, where $\sigma_{js}$ is stable weighted evaluation. For every
other index $r\circ T_j=0$. These are the two conclusions of VII.2.2 in the
notation of (4) and (7). No compatibility involving $s$ is assumed for a
ramified index, for which the parameter set can be empty.

## Identity

Let $K_j$ be the tensor family for the stable coefficient on $\mathbf M'$
at $S$. The hypothesis on $D$ expresses its construction by transferring both
factors of $K_j$, pushing along $q_j$, weighting by $a_j$ and summing over
**all** $j$. This is the expansion of the endoscopic coefficient at $S$ on
p. 785. The $S$ range is the one in (8) and in the expanded tensor formula
at the foot of that page.

The conclusion equates the stable contractions pushed along $p'_{js}$ and
transferred along $q'_{js}$, summed over good $j$ and $s$ with the two
weights, to the contraction of $D$ pushed along $p$. Thus the ramified terms
can be inserted after the weighted comparison. Identifying $D$ with the
ordinary coefficient for a proper Levi requires the separate inductive
comparison on p. 786. This identity assumes the maps and compatibilities
above and does not establish the change of indices of VI.6.5.
