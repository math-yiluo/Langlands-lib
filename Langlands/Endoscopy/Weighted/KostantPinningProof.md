# The principal lowering vector in linked root coordinates

`Langlands.Endoscopy.Weighted.kostantPinning` proves
[`KostantPinningStatement`](KostantPinning.md). Let $p$ be a split pinning
of an affine group scheme over a field $k$. Assume that $k$ has characteristic
zero or characteristic greater than twice `coxeterBound p.base`. Write
$e_a$ for the pinned simple vectors, $e=\sum_a e_a$ for `principalPlus p`,
$H$ for `principalH p` and $f$ for `principalMinus p`.

## Integral coordinates and their tangents

The [principal construction](../../Ngo/PrincipalConstructionProof.md)
gives `principalCocharacter_expansion`, an integral expression
$$
  \lambda=\sum_{\beta>0}\beta^\vee=\sum_{a\text{ simple}} c_a a^\vee.
$$
`existsUnique_principalExpansion` uses linear independence of the simple
coroots over $\mathbb Z$ to compare any two such expressions. This also
works when the simple coroots span a proper sublattice of the cocharacter
lattice.

Write $H_a$ for the tangent of $a^\vee$ in the ambient group. Evaluating
cocharacters at $1+\varepsilon$ and composing with the torus inclusion
is additive, since multiplication in the kernel of reduction modulo
$\varepsilon$ gives tangent addition. Applying this homomorphism to the
integral equation gives $H=\sum_a c_a H_a$ in `IsPrincipalExpansion.tangent`.
Here and below scalar coefficients of Lie vectors denote their images in $k$.

## A criterion for the negative sum

`IsPrincipalExpansion.lowering` considers any vectors $y_a$ of torus weight
$-a$ satisfying $[e_a,y_a]=c_a H_a$. For $b\ne a$ the bracket $[e_b,y_a]$
has weight $b-a$. This character is nonzero, and the difference of two
simple roots is excluded from the roots by `RootPairing.Base.sub_notMem_range_root`.
Thus its weight space is zero. Consequently
$$
  \left[e,\sum_a y_a\right]=\sum_a [e_a,y_a]=H=[e,f].
$$
The [principal grading](../../Ngo/PrincipalGradingProof.md) places both
$\sum_a y_a$ and $f$ in degree $-1$. The characteristic bound permits the
[two graded injectivity results](../../Algebra/GradedSl2SplittingProof.md).
First `disjoint_ker_raise` kills their difference, since it lies in the
kernel of $\operatorname{ad}(e)$. Hence $\sum_a y_a=f$. Next, if $y_a=0$,
then $[f,e_a]=0$ by the same vanishing of mixed brackets.
`disjoint_ker_lower` makes $\operatorname{ad}(f)$ injective in degree one,
contradicting $e_a\ne 0$. Thus each $y_a$ is nonzero.

## Construction and independence of the sum

`IsPrincipalExpansion.rootMaps` takes arbitrary linked additive maps
$x_a,x_{-a}$ from `SplitPinning.hasRootRankOneRelations`. Write $X_a,Y_a$
for their tangents at zero on the unit vector. By
[`LinkedRoots.tangent_mem` and `LinkedRoots.bracket_eq`](../../Ngo/PrincipalRootBracketProof.md)
they have weights $a,-a$ and satisfy $[X_a,Y_a]=H_a$. The pinning trivializes
the positive line, so $X_a=d_a e_a$ for some $d_a\in k$. Set $s_a=c_a d_a$.
Bilinearity gives
$$
  [e_a,s_aY_a]=c_a[d_a e_a,Y_a]=c_a H_a.
$$
Applying the criterion to $y_a=s_aY_a$ proves $s_a\ne0$ before any division.
In particular each $c_a$ is a unit in $k$.

Use the two maps $t\mapsto x_a(s_a^{-1}t)$ and $t\mapsto x_{-a}(s_a t)$.
Scalar multiplication commutes with the torus characters. On every test
scheme the substitution $(A,B)\mapsto(s_a^{-1}A,s_a B)$ preserves
$u=1+AB$ and commutes with multiplication by $u^{-1}$ when $u$ is a unit.
This proves the same `RootCell.RelationOver` with the original coroot.
The [derivative of a rescaled map](../../GroupScheme/Reductive/AffineRootLieDerivative.md)
gives the required positive normalization $c_a s_a^{-1}X_a=e_a$.

Finally, for **any** `KostantRootMaps p c` with tangents $E_a,E_{-a}$,
its normalization and rank-one relation give
$[e_a,E_{-a}]=c_a[E_a,E_{-a}]=c_a H_a$. The criterion applied to
$E_{-a}$ proves `KostantRootMaps.sum_neg`. If there are no roots,
the coefficient and map families are empty and the sum equals zero.
This field calculation concerns the pinning used for the negative sum.
The pinned Weyl correction and integral extension are separate questions.
