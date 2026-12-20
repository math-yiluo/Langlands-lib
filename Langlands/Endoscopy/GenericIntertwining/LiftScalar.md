# Scalar comparison for normalized left translation

`LiftScalarStatement` isolates the finite product calculation in AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Appendix A.6, Lemmas A.6.1 and A.6.2 and the proof of
A.6.1, pp. 151–156 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
It is a conditional reduction. It applies to units of $\mathbb C$ and
keeps the hypotheses on the parameter, the pinned action and the lifts
separate from the product identity.

## Indexing the factors

Use two paths, one in an additive group $V$ for dual Levi weights $\beta$,
the other in an additive group $R$ for reduced relative roots $a$. A path
consists of three finite positive sets, each disjoint from its negative,
and additive maps $w_1,w_2$ carrying each signed set into the next one.
Read signs at $y,w_1y,w_2w_1y$ on the first signed set. Then `first`,
`second`, `direct` use respectively the patterns $+-*$, $*+-$, $+*-$.
`returning` uses $+-+$, with corresponding sets denoted $B$ and $A$ in
$V$ and $R$. These definitions keep the second inversion set in source
coordinates. In the application one needs transport by $w_1$, including
transport of the local factors, to identify that product with the one
for the translated representation.

`Factors` supplies $e(\beta)$ and one `RankOne` record for each $a$.
The record determines a unit $f(a)$ and a class $P(a)$ in an additive
group $D$, intended for Weil representation classes. Write $p$ for the
induced trivial class from $F_a$, $s$ for the induced quadratic class
in the unitary case, and $b,c$ for the extension constants of $F_a$ and
$E_a$ over the ground field. In the $\mathrm{SL}_2$ case $(f,P)=(b,p)$.
In the $\mathrm{SU}(2,1)$ case $(f,P)=(c^2 b^{-1},p+s+s)$, including the
double root. Each multiplier $\kappa$ is the product of $e$ on its dual
inversion set divided by the product of $f$ on its reduced inversion set.

## Assumptions and conclusion

`Comparison` uses an embedding $i:X\hookrightarrow T$ of additive groups
for the split central and ambient cocharacter lattices. It supplies a
character $\chi$ on $X$ and a determinant $d$ on $D$, both written as
additive maps to `Additive ℂˣ`. In the application $\chi$ evaluates the
corresponding dual characters on the Levi component of the parameter at
a reciprocity lift of $-1$, and $d$ takes determinants at this lift.
`Compatible` requires the following identities.

* The image of $x\in X$ is the sum of a finite set of absolute coroots.
  Their restriction labels all belong to $B$. For each $\beta\in B$ the
  sum of the coroots with that exact label is $i(t_\beta)$, where
  $t_\beta$ is `weight β`. This uses disjoint weight spaces when both a
  weight and its double occur. Grouping together multiples belongs to the
  reduced-root calculation of $P$.
* For $\beta\in B$, with $U_\beta$ and $H_\beta$ the parameter and pinned
  classes, one has $e(\beta)e(-\beta)=d(U_\beta)$ and
  $d(U_\beta)=\chi(t_\beta)d(H_\beta)$. Also
  $\sum_{\beta\in B} H_\beta=\sum_{a\in A}P(a)$ in $D$.
* For $a\in A$, $f(-a)=f(a)$ and $b^2=d(p)$. In the unitary case
  $b^4=c^4=d(s)^2=1$.

The conclusion is
\[
 \kappa_1\kappa_2=\kappa_{21}\chi(x).
\]
Here $\kappa_{21}$ uses `direct`. Identifying $\chi(x)$ with the central
character at the lift discrepancy and establishing the assumptions for
actual parameters and root spaces are separate mathematical inputs.
