# Projection and restriction of a modified chamber family: proofs

`Langlands.Endoscopy.Weighted.ChamberWeight.modifiedProjection` proves
[`ModifiedProjectionStatement`](ModifiedProjection.md). Its three parts are
`projectModification`, `restrictProjection` and `restrictModification`. The
conventions and the sources (Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, II.1.5, and Arthur, *The local behaviour
of weighted orbital integrals*, §§5–6) are those of the statement's page.
Write $\operatorname{pr}_b$ for the orthogonal projection to $b$, which is
`restrictedRoot b` on root vectors. The symmetric height
[`modified`](RootWeight.md) is

$$
 \operatorname{mod}(H,\alpha,t)_P=H_P-\sum_i \tfrac{t_i}{2}\,
 \operatorname{pr}_a(\pm_P\alpha_i),
$$

where $\pm_P\alpha_i$ is $\alpha_i$ if $\alpha_i\in P$ and $-\alpha_i$
otherwise.

## Projection of the modified heights

Let $t_i^+=\max(t_i,0)$ and $t_i^-=\max(-t_i,0)$, so $t=t^+-t^-$ with both
parts nonnegative. The height is linear in the pair $(H,t)$, so
`modified_split` gives

$$
 \operatorname{mod}(H,\alpha,t)=\operatorname{mod}(H,\alpha,t^+)
 -\operatorname{mod}(0,\alpha,t^-),
$$

and likewise on $b$ for $H'$, $\beta$ and the parameters $c_it_i$, using
$c_it_i=c_it_i^+-c_it_i^-$. These four heights are the decompositions that
`SignedUnder` asks for.

*Positivity.* `isPositiveOrthogonalSet_neg_modified` shows that for
nonnegative parameters the negatives of $\operatorname{mod}(H,\alpha,s)$
form a positive orthogonal set whenever those of $H$ do. By
`modified_eq_add_moved` the symmetric height is the one-sided height `moved`
plus the common vector $\tfrac12\sum_i s_i\operatorname{pr}_a\alpha_i$. A
common vector leaves every difference across a wall unchanged, and
`rootHull` gives positivity for `moved`. The zero heights qualify
(`isPositiveOrthogonalSet_neg_zero`). The parameters $c_it_i^\pm$ on $b$ are
nonnegative because $c_i\ge 0$ by `ProjectsRoots`.

*Heights under.* `heightsUnder_modified` shows that `HeightsUnder` passes
from $(H',H)$ to $(\operatorname{mod}(H',\beta,ct),\operatorname{mod}(H,\alpha,t))$
for every real $t$. Fix a regular point $h$ of $b$ for $R'$ and a chamber
$S$ of $a$ containing every root of $R$ positive at $h$. Since $b\le a$, the
projection to $b$ of $\operatorname{pr}_a\gamma$ is $\operatorname{pr}_b\gamma$
(`Submodule.starProjection_comp_starProjection_of_le`), and
$\operatorname{pr}_b H_S=H'_{P'}$ for the chamber $P'$ of $h$. So it is
enough to compare the root terms, which `smul_restrictedRoot_sign` does:

$$
 c_i\operatorname{pr}_b(\pm_{P'}\beta_i)=\operatorname{pr}_b(\pm_S\alpha_i).
$$

If $\operatorname{pr}_b\alpha_i=0$ both sides vanish, since
$\operatorname{pr}_b\alpha_i=c_i\operatorname{pr}_b\beta_i$. Otherwise
$c_i>0$ and $\operatorname{pr}_b\beta_i\ne0$, so regularity gives
$\langle\beta_i,h\rangle\neq0$. As $h\in b$,
$\langle\alpha_i,h\rangle=c_i\langle\beta_i,h\rangle$ has the same sign.
If it is positive, $\beta_i\in P'$ and $\alpha_i\in S$. If it is negative,
$\beta_i\notin P'$, the root $-\alpha_i$ of $R$ (`neg_mem_rootSet`) is
positive at $h$ and hence lies in $S$, and then $\alpha_i\notin S$ because
$S$ is the set of roots positive at a point. In both cases the two sign
choices agree. The zero heights satisfy `HeightsUnder` trivially
(`heightsUnder_zero`).

## Restriction of a signed comparison to faces

Let $x\in b$ and $Q'=\operatorname{posSet}(R',x)$, $Q=\operatorname{posSet}(R,x)$.
These are faces of $b$ and of $a$ since $b\le a$. For a decomposition
$H'=U'-V'$, $H=U-V$ witnessing `SignedUnder`, `restrictProjection` takes
the restrictions $S\mapsto U'(Q'\cup S)$ and so on. Positivity of their
negatives for the Levi root sets is `isPositiveOrthogonalSet_face`. The
restricted pairs satisfy `HeightsUnder` for the two Levi root sets by
`HeightsUnder.simultaneous_face`. Its proof perturbs $x$ by a small positive
multiple of a regular point $h$ of the first Levi, chosen for the union of
both root sets. This keeps the signs of the roots not vanishing at $x$ and
adds the signs at $h$ of the vanishing ones. The differences restrict
pointwise.

## Restriction of the modified heights to a face

Let $Q$ be a face of $a$ and $L$ its Levi root set `leviRoots R Q`, a root
set (`isRootSet_leviRoots`) with Levi space $a$
(`isLeviSpace_leviRoots_of_mem_faces`). For a chamber $S$ of $a$ for $L$ we
have $S\subseteq L$. For a retained index, $\alpha_i\in L$, hence
$\alpha_i\notin Q$, and so $\alpha_i\in Q\cup S$ exactly when
$\alpha_i\in S$. For an omitted index, $\alpha_i\notin L\supseteq S$, and
so $\alpha_i\in Q\cup S$ exactly when $\alpha_i\in Q$. Splitting the sum
over the indices accordingly (`Finset.sum_filter_add_sum_filter_not`) gives,
on every chamber $S$ of $L$,

$$
 \operatorname{mod}(H,\alpha,t)_{Q\cup S}=z+G_S,\qquad
 z=-\sum_{\alpha_i\notin L}\tfrac{t_i}{2}\operatorname{pr}_a(\pm_Q\alpha_i),
$$

where $G$ is the modification of $S\mapsto H_{Q\cup S}$ by the retained
indices and $z$ does not depend on $S$.

The negatives of $S\mapsto H_{Q\cup S}$ are positive orthogonal for $L$ by
`isPositiveOrthogonalSet_face`, so `rootHull` makes the exponentials of
$G$ a family for $L$. Then the first part of `rayFormula` gives the limit
of the family sum of $G$ through the regular set at zero, and this limit is
`twistedWeight` of $G$. By `cM_heightFamily_shift` the family sum of the
restricted modified heights is the family sum of $G$ multiplied by
$e^{-i\Lambda(z)}$. This factor tends to $1$, so both sums have the same
limit. The regular set is dense (`dense_weightRegular`), so the filter is
nontrivial and the limit is the value of `twistedWeight` on the left. No
family property of the restricted modified heights is needed.
