# The Iwasawa decomposition for split even special orthogonal groups

`Langlands.Endoscopy.EvenOrthogonal.MatrixModel.splitIwasawaStatement` proves
[`SplitIwasawaStatement`](ClassicalIwasawaStatement.md). Fix a $p$-adic field $F$, $m\ge 0$,
a discriminant $d$ with a square root $r$, and a standard flag $s$. Let $r'$ be
`s.wing.getD r` and let $K$ be
`integralModel F ⟨s.cuts, some r'⟩`, which is `wingModel F s r`. The statement asks that $K$
is a compact model for the Jacquet cell of $s$ and its standard parabolic $P$.
`isCompact_wingModel`, `isOpen_wingModel` and `long_mem_wingModel` from
[`EvenOrthogonalWingModel`](EvenOrthogonalWingModel.md) supply compactness, openness and the
long representative. The rest of the module proves the decomposition $G = PK$ with
$G =$ `points m d`.

The argument is the elementary proof of the Iwasawa decomposition for a split orthogonal
group. Reduce the first $m$ columns of $g^{-1}$ by integral isometries, then show that what
remains lies in the parabolic.

## The split form

Write $N = 2m+2$ and $\bar k = N-1-k$ (`Fin.rev`). `splitForm K m` is the symmetric
bilinear form
$$B(x,y)=\sum_k x_k\,y_{\bar k}$$
on $K^N$, for any field $K$. It is `UnitaryGroup.epsilonFormOf` for the identity
involution, $\varepsilon=1$ and the Gram matrix `splitGram m`
([`EpsilonForm`](../../Group/Unitary/EpsilonForm.md)). Its basic properties are:

- `twist_splitGram_iff`: being fixed by `twist (splitGram m)` is equivalent to preserving $B$.
- `inv_apply_of_invariant`: the inverse of an isometry $g$ is
  $(g^{-1})_{xy} = g_{\bar y\bar x}$.
- `mem_integralSubgroup_of_invariant`: an isometry with entries in a subring $O$ lies in
  `integralSubgroup (Coord m) O`.
- `det_eq_one_or_of_twist`: an isometry has determinant $\pm1$.
- `det_eq_one_of_upper`: an upper triangular isometry has determinant $1$. Its diagonal
  entries at $k$ and $\bar k$ multiply to $1$, and $k\ne\bar k$ (`rev_ne_self`).

## Wing coordinates

Let $W$ be `wingBasis m r'`. `wingRep F r'` is the homomorphism $g\mapsto W^{-1}gW$ on
`points m d`. `conj_mem_points_iff` and `wingBasis_twist_form` show that
$W^{-1}gW$ preserves $B$ and has determinant one (`wingRep_mem`). `wingCoordinates F r'`
packages this as `IsotropicFlagCoordinates` with $m$ outer pairs, as defined in
[`IsotropicFlagReduction`](IsotropicFlagReduction.md). The axis condition
$B(e_i,x)=x_{\bar i}$ is `splitForm_single_left`.

## Reduction of one isotropic vector

`exists_reduce` works over any field $K$ with a valuation $v$, writing $O$ for `v.integer`.
Its input is $i$ with $i<m$ and a nonzero $z$ with $B(z,z)=0$ such that $z_j=z_{\bar j}=0$
for all $j<i$. It produces an isometry $\kappa$ of determinant one with entries in $O$, lying
in `initialFlag K N i`, with $(\kappa z)_j = 0$ for $j\ne i$. The construction has four steps.

1. **Pivot.** Choose $a$ with $v(z_a)$ maximal. Then $z_a\ne0$, and $w=z_a^{-1}z$ has
   entries in $O$ with $w_a=1$. Neither $a$ nor $\bar a$ is below $i$.
2. **Signed permutation.** `exists_perm` gives a permutation $\sigma$ commuting with
   `Fin.rev`, with $\sigma(a)=\bar i$, fixing every coordinate outside
   $\{a,\bar a,i,\bar i\}$. It is the identity if $a=\bar i$ and the transposition of
   $i,\bar i$ if $a=i$. Otherwise it is the product of the disjoint transpositions
   $(a\ \bar i)$ and $(\bar a\ i)$. The monomial matrix $\pi$ of $\sigma$ is an isometry
   (`twist_monomial`) with entries in $\{0,1\}$. It fixes $e_y$ for $y<i$, so it lies in the
   initial flag. The vector $w'=\pi w$ is isotropic, has entries in $O$ and has
   $w'_{\bar i}=1$.
3. **Chord reflection.** Since $B(e_i,e_i)=0=B(w',w')$ and
   $B(w',w'-e_i)=-w'_{\bar i}=-1$, the chord reflection
   `EpsilonHermitianForm.chordMatrix` of [`Chord`](../../LinearAlgebra/EpsilonHermitian/Chord.md)
   sends $w'$ to $e_i$ and preserves $B$ (`chordMap_pair`). With $u=w'-e_i$ its columns are
   $e_y+u_{\bar y}\,u$, so its entries lie in $O$. For $y<i$ we have $u_{\bar y}=0$, so it
   fixes $e_y$. The product $\chi\pi$ sends $z$ to $z_a e_i$.
4. **Determinant.** $\det(\chi\pi)=\pm1$. If it is $-1$, multiply on the left by
   `swapMatrix m`, the exchange of the middle coordinates $m$ and $m+1$. This matrix is an
   integral isometry of determinant $-1$ that fixes $e_x$ for $x<m$, in particular $e_i$ and
   the initial flag.

`wingReducesLines` transports $\kappa$ to $k=W\kappa W^{-1}$. This lies in `points m d` by
`conj_mem_points_iff`, and in $K$ because $W^{-1}kW=\kappa$ is integral. So $K$ satisfies
`ReducesLines`, with $v$ the valuation `ValuativeRel.valuation F.Carrier`.

## Membership in the parabolic

`upper_of_almost` assumes $2\ne0$. It takes an isometry $g$ of determinant one whose
entries $g_{xy}$ with $y<x$ vanish whenever $y<m$ or $\bar x<m$, and proves $g$ upper
triangular. Only the entry $(m+1,m)$ needs proof. Columns $m$ and $m+1$ of $g$ vanish below
row $m+1$. On such vectors $B$ involves only the middle pair (`splitForm_of_low`). Write
$a=g_{m,m}$, $b=g_{m,m+1}$, $c=g_{m+1,m}$, $d=g_{m+1,m+1}$. Invariance of $B$ on the
corresponding coordinate vectors gives
$$2ac=0,\qquad 2bd=0,\qquad ad+bc=1.$$
Suppose $c\ne0$. Then $a=0$, so $bc=1$ and $d=0$. Hence $g\cdot$`swapMatrix m`, which swaps
columns $m$ and $m+1$, is an upper triangular isometry of determinant $-1$. This contradicts
`det_eq_one_of_upper`.

`mem_standardParabolic_of_wingRep` applies this to $W^{-1}gW$ and uses
`BlockShape.upperTriangularSubgroup_le_parabolic`. If $s$ has a wing, its basis is $W$ and
membership is read off directly. If $s$ has no wing, its basis is $1$ and its cuts are
`s.cuts.widen`. Then $g=W(W^{-1}gW)W^{-1}$, where $W$ and $W^{-1}$ are middle block
matrices (`isMiddleBlock_wingBasis`, `isMiddleBlock_wingBasis_inv`). The labels
`SplitBC.cutLabel .sp c.widen` vanish on both middle coordinates (`cutLabel_widen_mid`,
`cutLabel_widen_mid'`). So these matrices lie in the parabolic
(`mem_parabolic_widen_of_isMiddleBlock`).

Finally, `IsotropicFlagCoordinates.ReducesLines.factor_of_entries` combines the reduction
with this membership test. It reduces the first $m$ columns of $g^{-1}$ and gives $g=pk$
with $p\in P$ and $k\in K$.
