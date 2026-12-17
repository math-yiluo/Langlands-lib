# Finiteness of stabilizers for the induced abelian action

`Langlands.AbelianScheme.quasiLiftStabilizers` proves
`Langlands.AbelianScheme.QuasiLiftStabilizersStatement`. The argument
isolates the geometric step in Ngô's proof of Corollary 7.5.4 of
*Le lemme fondamental pour les algèbres de Lie*, printed p. 124.
Proposition 7.5.3 on p. 123 supplies a quasi-lift in the finite field
setting. Here we assume the relation $q\circ a=[N]$ with $N>0$ over
an arbitrary field. The cohomological freeness assertion of the
corollary lies outside this result.

## Restriction of the acting group

Let $b$ be an action of $P$ on $X$ over $S$, and $f\colon H\to P$ any
homomorphism. On a test scheme, the stabilizer for the restricted action
consists of pairs $(h,x)$ such that $b(f(h),x)=x$. Sending such a pair to
$(f(h),x)$ exhibits this stabilizer as the pullback of the original one
along $f$ over $P$. In `isPullback_restrictMap` the inverse construction
uses `stabLift`, and equality follows by comparing the group and point
projections. Forgetting to schemes preserves this pullback, so if $f$ is
affine, the map between the two stabilizer schemes is affine.

For a geometric point $x\colon\operatorname{Spec}K\to X$, write $P_x$
and $H_x$ for the stabilizer fibres. The map $H_x\to P_x$ is the base
change of the map of stabilizer schemes along the projection
$P_x\to\operatorname{Stab}(b)$. The proof checks this by pasting
pullback squares over $X$. Thus $H_x\to P_x$ is affine, so $H_x$ is
affine whenever $P_x$ is. This proves `affine_restrict` for the full
scheme-theoretic fibres, including any nonreduced structure.

When $H$ is proper over $S$, `isClosedImmersion_fibreIncl` embeds $H_x$
as a closed subscheme of $H\times_S\operatorname{Spec}K$. Hence $H_x$
is proper over $K$. If $H_x$ is affine, its projection to
$\operatorname{Spec}K$ is also affine and therefore finite by
`IsFinite.iff_isProper_and_isAffineHom`. This proves `finite_of_proper`.

## The quasi-lift

Over a field the group scheme $P$ is separated by
`GroupScheme.fieldSeparated`. Consequently
$q\colon P\to A$ is separated, and $q\circ a=[N]$ is finite by
`GroupScheme.multiplicationIsogeny` for $N>0$. Here `zpow_natCast`
identifies the natural multiple of the identity with the integer
multiplication map after forgetting to group schemes. The lemma
`IsFinite.of_comp` now gives finiteness of $a$ in `finite_quasiLift`.
In particular $a$ is affine. Since $A$ is proper, the two results above
apply with $H=A$ and $f=a$.
