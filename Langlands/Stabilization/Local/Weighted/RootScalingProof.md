# Proof of the root scaling laws

`Langlands.Stabilization.Local.Weighted.rootScalingLaws` proves
`RootScalingLaws`, the root-theoretic assertions of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.8,
printed pp. 204–206, (1)–(3) and (5). The definitions are those of
`Langlands.Stabilization.Local.Weighted.RootScaling` and
`Langlands.GMFamily.IsRootSet`. Throughout, $R$ is a root set, $B$ is
admissible on $R$ and $j(\alpha)=B(\alpha)^{-1}\alpha$ is `scaledRoot B`.
The reflection through $\alpha$ is
$s_\alpha(\beta)=\beta-\frac{2\langle\beta,\alpha\rangle}{\langle\alpha,\alpha\rangle}\alpha$,
written out as in `IsRootSet` and `AdmissibleB`. Every assertion reduces to
two facts: reflection commutes with $j$, and the scaled Cartan numbers are
integers.

## Reflections and scaling

`reflect_smul_left` shows $s_{c\alpha}=s_\alpha$ for $c\neq0$, so the
reflection depends only on the line of $\alpha$. `reflect_smul_right`
shows $s_\alpha(c\beta)=c\,s_\alpha(\beta)$. `AdmissibleB.cast_pos` gives
$B(\alpha)>0$ as a real number for $\alpha\in R$. Then
`scaledRoot_reflect` proves

$$
j(s_\alpha\beta)=s_{j(\alpha)}\,j(\beta)\qquad(\alpha,\beta\in R).
$$

The second clause of `AdmissibleB` gives $B(s_\alpha\beta)=B(\beta)$, so
$j(s_\alpha\beta)=B(\beta)^{-1}s_\alpha\beta=s_\alpha(j\beta)$, and
$s_\alpha=s_{j(\alpha)}$.

## Scaled Cartan numbers

`cartan_inv_smul` computes, for nonzero reals $a,b$,

$$
\frac{2\langle b^{-1}\beta,a^{-1}\alpha\rangle}{\langle a^{-1}\alpha,a^{-1}\alpha\rangle}
=\frac ab\cdot\frac{2\langle\beta,\alpha\rangle}{\langle\alpha,\alpha\rangle}.
$$

`scaledCartan_int` shows that the Cartan number of $j(\beta)$ against
$j(\alpha)$ is an integer for $\alpha,\beta\in R$. If
$\langle\beta,\alpha\rangle=0$ it is $0$. Otherwise $\alpha$ and $\beta$
are joined by one step of `SameComponent`, and the third clause of
`AdmissibleB` at $\alpha$ gives two cases. If $B$ is constant on the
component, then $B(\alpha)=B(\beta)$ and the scaled number is the original
$2\langle\beta,\alpha\rangle/\langle\alpha,\alpha\rangle$. If
$B/\langle\cdot,\cdot\rangle$ is constant on the component, then
$B(\alpha)/B(\beta)=\langle\alpha,\alpha\rangle/\langle\beta,\beta\rangle$
and the scaled number is the transposed
$2\langle\alpha,\beta\rangle/\langle\beta,\beta\rangle$. Both are integers
because $R$ is a root set. `root_inner_self_ne_zero` records that
$\langle\alpha,\alpha\rangle\neq0$, since $0\notin R$.

## Scaling

`scaledRoot_injOn` proves injectivity. If $j(\alpha)=j(\beta)$, then
$\beta=c\alpha$ with $c=B(\beta)/B(\alpha)\neq0$. So
$\langle\alpha,\beta\rangle\neq0$ and $\alpha,\beta$ lie in one component.
If $B$ is constant there, then $c=1$. Otherwise
$B(\beta)/\langle\beta,\beta\rangle=B(\alpha)/\langle\alpha,\alpha\rangle$
with $B(\beta)=cB(\alpha)$ and
$\langle\beta,\beta\rangle=c^2\langle\alpha,\alpha\rangle$. This gives
$(c-1)\,c\,B(\alpha)\langle\alpha,\alpha\rangle=0$, hence $c=1$. In both
cases $\beta=\alpha$.

`coroot_scaledRoot` is the coroot clause:
$\frac{2}{\langle j\alpha,j\alpha\rangle}j(\alpha)=B(\alpha)\frac{2}{\langle\alpha,\alpha\rangle}\alpha$,
which is `scaledCoroot B α`. It is a direct computation.

`isRootSet_scaledRoots` proves that `scaledRoots R B` is a root set. It
omits $0$ because $B(\alpha)^{-1}\neq0$ and $\alpha\neq0$. It is stable
under reflections by `scaledRoot_reflect`, since $s_\alpha\beta\in R$. Its
Cartan numbers are integers by `scaledCartan_int`.

`AdmissibleB.mono` shows that admissibility passes from $R$ to every subset
$S$. A `SameComponent S` chain is a `SameComponent R` chain
(`Relation.ReflTransGen.mono`), so the constancy on components of $R$
restricts to the components of $S$. The other two clauses of `AdmissibleB`
are pointwise.

`isRootSet_iff_scaledRoots` proves, for $S\subseteq R$, that $S$ is a root
set exactly when `scaledRoots S B` is. The forward direction applies
`isRootSet_scaledRoots` to $S$ with `AdmissibleB.mono`. For the converse,
$0\notin S$ and the integrality of the Cartan numbers of $S$ come from $R$.
For $\alpha,\beta\in S$, stability of $j(S)$ and `scaledRoot_reflect` give
some $\gamma\in S$ with $j(\gamma)=j(s_\alpha\beta)$. Since
$s_\alpha\beta\in R$, injectivity gives $\gamma=s_\alpha\beta$, so
$s_\alpha\beta\in S$.

## Levi flats and positive sets

`span_scaledRoot` shows that $j(\alpha)$ and $\alpha$ span the same line,
by `Submodule.span_singleton_smul_eq`. Also
$\langle j\alpha,h\rangle=B(\alpha)^{-1}\langle\alpha,h\rangle$ vanishes
exactly when $\langle\alpha,h\rangle$ does. `leviSpaceOf_scaledRoots`
compares the two infima of orthogonal complements by `le_antisymm`. Each
hyperplane of one family occurs in the other, so
`leviSpaceOf (scaledRoots R B) h = leviSpaceOf R h`.

`posSet_scaledRoots` rewrites the filter of an image as the image of a
filter (`Finset.filter_image`). Since $B(\alpha)^{-1}>0$,
$\langle j\alpha,h\rangle>0$ exactly when $\langle\alpha,h\rangle>0$
(`mul_pos_iff_of_pos_left`). Hence the scaled roots positive at $h$ are the
images of the roots positive at $h$.

## Integral selections

`isRootSet_selectedRoots` proves that `selectedRoots R B D` is a root set
for every $\mathbb Z$-submodule $D$. It is a subset of $R$, which gives
$0\notin$ and integrality. If $j(\alpha),j(\beta)\in D$, then
`scaledRoot_reflect` and `scaledCartan_int` write
$j(s_\alpha\beta)=j(\beta)-n\,j(\alpha)$ with $n\in\mathbb Z$
(`Int.cast_smul_eq_zsmul`). This lies in $D$.

`isRootSet_multipleRootsB` proves that `multipleRootsB R B a v` is a root
set. The restriction `restrictedRoot a` is the orthogonal projection onto
$a$, which is linear. If $j(\alpha)|_a=k v$ and $j(\beta)|_a=m v$, then
$j(s_\alpha\beta)|_a=m v-n(k v)=(m-nk)v$, where $n$ is the integer of
`scaledCartan_int`. This is the integral selection by the inverse image of
$\mathbb Zv$ under restriction.

`mem_multipleRootsB_of_restrictedRoot_eq_zero` shows that a root
$\alpha\in R$ with $\alpha|_a=0$ lies in `multipleRootsB R B a v`, since
$j(\alpha)|_a=B(\alpha)^{-1}\alpha|_a=0=0\cdot v$.

In both selections $B$ remains admissible by `AdmissibleB.mono`, since
both are subsets of $R$ (`Finset.filter_subset`).

`rootScalingLaws` assembles these lemmas in the order of the clauses of
`RootScalingLaws`. The lemmas before `isRootSet_multipleRootsB` do not use
finite dimensionality. The selection by restriction uses it only through
the orthogonal projection onto $a$.
