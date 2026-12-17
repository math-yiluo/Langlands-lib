# The split pinned involution on standard block subgroups

`Langlands.Endoscopy.Truncation.pinnedBlocks` proves
[`PinnedBlocksStatement`](PinnedBlocks.md) for every commutative base ring
and every rank. The construction `pinnedIso` gives an explicit witness.
The proof of `IsPinned.reversesBlocks` applies to any group scheme
automorphism satisfying `IsPinned`.

## The matrix action

Write $r(i)=n-1-i$ and $d_i=(-1)^i$ in zero-based coordinates. Factor the
signed antidiagonal of [the statement](PinnedBlocks.md) as the diagonal
$D=\operatorname{diag}(d_i)$ times the permutation matrix for $r$.
Accordingly, `pinnedMatrix` composes three multiplicative equivalences over
an arbitrary commutative ring $A$. It applies `matrixContragredient`,
relabels both indices by `Fin.revPerm`, then conjugates by $D$. The
[diagonal cocharacter](../../GroupScheme/Dynamic/GeneralLinear.md)
`diagonalUnits` with weights $i$ evaluated at the unit $-1$ gives $D$.
Since this unit is its own inverse, diagonal multiplication yields

$$\theta(g)_{ij}=d_i(g^{-1})_{r(j),r(i)}d_j.$$

The formula commutes with every coefficient ring homomorphism because the
induced group homomorphism preserves inverses and the ring homomorphism
preserves the signs. To compute $\theta^2$, use
$\theta(g)^{-1}=\theta(g^{-1})$ and apply the formula again. Both indices
return to their original values. The two pairs of signs each contribute
$d_kd_{r(k)}=(-1)^{n-1}$, so their product is one. This entrywise argument
also covers rank zero, where there are no indices to check.

## From matrices to the group scheme

Following the construction of the
[contragredient automorphism](../../GroupScheme/GeneralLinearContragredient.md),
`pinnedPoints` transports $\theta$ through `pointsEquiv` over the ring of
global sections of each test scheme $T$ over $\operatorname{Spec} R$.
Compatibility with coefficient maps gives naturality in $T$, so
`GroupScheme.isoOfPoints` represents the resulting multiplicative
equivalences by `pinnedIso R n`. `pointsEquiv_pinnedIso` identifies its
action on global sections. The matrix involution then gives the square
identity of morphisms by `hom_ext_points`.

For an affine test with coefficient algebra $S$,
`affinePointsEquiv_pinnedIso` compares the two matrices over $S$ after
mapping them to global sections by `Corepresented.affineSectionsIso S` in
the inverse direction. This map on matrices is injective since it comes
from an isomorphism. `pointsEquiv_eq_affinePointsEquiv` and
`pinnedMatrix_map` reduce the comparison to the formula on global sections.
Together the two formulas and the square identity give `isPinned_pinnedIso`.

## Reversal of cuts and inverse images

As in the [cut calculation for the GL Aubert complex](../TwistedAubert/GLChainProof.md),
a cut after $a$ reflects to the cut after $n-2-a$. The inequality
$r(i)\le n-2-a$ holds exactly when $i>a$. Thus reversal exchanges the two
sides of every cut. By `blockIndex_eq_iff_cut_sides`, positions in the same
block go to positions in the same block and conversely. Monotonicity of
block labels then gives strict reversal of the order of distinct blocks.

Let $H_s$ be any one of the three block subgroup functors and let $s'$ be
`reflect s`. Fix any test scheme and take $g\in H_{s'}(T)$ in global-section
coordinates. Its inverse is also in this subgroup. Apply the signed formula
to the entries required for membership in $H_s(T)$.

* For the parabolic, a position $(i,j)$ below the block diagonal gives a
  position $(r(j),r(i))$ below the reflected block diagonal. Its entry
  vanishes by `mem_parabolic_iff_blockIndex`.
* For the Levi, distinct blocks stay distinct, so the corresponding zeros
  follow from `mem_leviSubgroup_iff_blockIndex`.
* For the unipotent radical, `mem_unipotentSubgroup_iff_blockIndex` requires
  the identity entries on and below the block diagonal. These positions
  correspond under the same transformation. Off the ordinary diagonal the
  entries remain zero, and on the diagonal the signs give $d_i^2=1$.

This proves $e(H_{s'}(T))\subseteq H_s(T)$. Applying it to $e(x)$ and using
$e^2=1$ gives $e(x)\in H_{s'}(T)\Rightarrow x\in H_s(T)$. Applying it with
the cuts reflected gives the converse because reflection squares to the
identity. `IsPinned.comap_reflect` uses `SubgroupFunctor.mem_comap` and
extensionality over all $T$ to obtain the three asserted equalities of
subgroup functors.
