# Flag stabilizers and Levi products for p-adic Sp and odd SO

Let $F$ be a p-adic field (`PadicField p`) with its canonical topology. Let $G$ be
`SplitBC.points b n F.Carrier`, that is $\mathrm{Sp}_{2n}(F)$ or
$\mathrm{SO}_{2n+1}(F)$ in the antidiagonal realization of AGIKMS A.3, on the
coordinates `Index b n` $=\{0,\dots,N-1\}$ with $N=2n$ or $2n+1$. A set of cuts $c$
(`EvenOrthogonal.Cuts n`) is a finite set `c.ends` of integers in $[1,n]$. For
$k\in$ `c.ends` the block of $k$ is the interval $[\,$`c.start k`$,k)$, where
`c.start k` is the largest cut below $k$ (or $0$), and its width `c.width k` is
$k-{}$`c.start k`. The largest cut is `c.last`. The standard parabolic subgroup
`standardParabolic F c` of `Langlands.Endoscopy.Classical.SplitBCJacquetCell` has
the subgroup $P$ of matrices that are block upper triangular for the labels
`cutLabel b c` and the Levi subgroup $M$ of the block diagonal ones.

AGIKMS describe the standard parabolic subgroups of a classical group in two
ways. $P$ is the stabilizer of a flag of totally isotropic subspaces (§6.4 for a
maximal parabolic: $P$ stabilizes $V_+$). Its Levi subgroup is
$M\cong\mathrm{GL}_{k_1}(F)\times\dots\times\mathrm{GL}_{k_t}(F)\times G_0$ with
$G_0$ a classical group of the same type (§1.10, §5). This module states that the
matrix subgroups of `standardParabolic F c` have exactly these descriptions. Both
statements quantify over the prime $p$, the p-adic field $F$, the family $b$, the
rank $n$ and the set of cuts $c$. The module states them and does not prove them.

## The coordinates

- `blockPos b c k i` is the coordinate `c.start k + i` of the $i$-th basis vector of
  the block of the cut $k$, for `i : Fin (c.width k)`. The lemma
  `start_add_width_le` shows `c.start k + c.width k ≤ n`, so it is a coordinate.
- `middlePos b c x` is the coordinate `c.last + x`, for `x : Index b (n - c.last)`.
  These are the coordinates of the middle block, on which the group of the same
  family and rank $n-{}$`c.last` acts.

## The statements

- `FlagStabilizerStatement`: an element $g$ of $G$ lies in $P$ if and only if, for
  every cut $k\in$ `c.ends`, the matrix $g$ maps the subspace
  `flag b n F.Carrier k` onto itself. The subspace `flag b n F k` is spanned by
  the first $k$ standard basis vectors. For $k\le n$ it is totally isotropic for
  the form of $G$ (part of `SplitBC.FlagStatement`, proved by the theorem
  `SplitBC.flagStatement`). So $P$ is the stabilizer of the isotropic flag of the
  cuts.
- `LeviStatement`: there is an isomorphism of topological groups
  $$e:\ \prod_{k\in c.\mathrm{ends}}\mathrm{GL}_{\mathrm{width}\,k}(F)\times
  G_{n-c.\mathrm{last}}\ \xrightarrow{\ \sim\ }\ M,$$
  with the product written `c.Blocks F.Carrier × points b (n - c.last) F.Carrier`.
  The isomorphism puts the block $a_k$ in the coordinates of the cut $k$ and the
  element $h$ of the smaller group in the middle coordinates:
  $e(a,h)$ has the entry $(a_k)_{ij}$ at `(blockPos b c k i, blockPos b c k j)`
  and the entry $h_{xy}$ at `(middlePos b c x, middlePos b c y)`.
- `LeviHypothesesStatement` is the conjunction of the two statements, in this
  order, at the same universe level.

The entries of $e(a,h)$ at the coordinates fixed by the statement determine $e$,
because $e$ is an isomorphism onto $M$. The other entries are determined by the
group. A block diagonal element of $G$ has zero entries outside its diagonal
blocks, and the form forces the block at the reflected coordinates
$N-1-{}$`blockPos b c k i` to be the inverse transpose of $a_k$.

## Scope

The statements are about the split groups $\mathrm{Sp}_{2n}$ and
$\mathrm{SO}_{2n+1}$ of `SplitBC.points`. Quasi-split even orthogonal groups,
unitary groups and the disconnected group $\mathrm{O}_{2n}$ are not covered here.
The topology on the product is the product of the topologies of the general
linear groups, as unit groups of matrix rings, and of the subspace topology of
`points b (n - c.last) F.Carrier`; the topology on $M$ is the subspace topology.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3: Appendix A.3 for
the matrix realization of the groups, §1.10 and §5 for the Levi subgroups
$\mathrm{GL}_{k_1}\times\dots\times\mathrm{GL}_{k_t}\times G_0$ of standard
parabolic subgroups, and §6.4 for a standard parabolic subgroup as the stabilizer of
a totally isotropic subspace.
