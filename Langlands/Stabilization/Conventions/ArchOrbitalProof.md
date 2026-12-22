# Proof of the archimedean orbital comparison

`Langlands.Stabilization.Conventions.archOrbital` proves
`ArchOrbitalStatement` from `Langlands.Stabilization.Conventions.ArchOrbital`.
The notation $A_p,d,s_p,t_\delta,k_p,I_p,O_p$ is that of `ArchOrbital.md`.

## Trailing coefficients

For an endomorphism $S$ of a finite-dimensional vector space put
$K=\ker(I-S)$. `ArchOrbital.trailing_moving` shows that the trailing
coefficient of the characteristic polynomial of $S-I$ is the moving
determinant $\det(I-S\mid V/K)$ whenever the latter is nonzero. The
characteristic polynomial of $S-I$ factors through the invariant
subspace $K$ by `FiniteRepresentation.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ`.
On $K$ the map $S-I$ is zero, contributing $X^{\dim K}$. On $V/K$ the
induced map is the negative of the one induced by $I-S$, so the constant
coefficient of its characteristic polynomial is the moving determinant.
When that constant coefficient is nonzero, the trailing coefficient of
the product is this constant.

`ArchOrbital.discriminant` applies this to the twisted differential at a
twisted semisimple point of a twist of finite geometric outer order over a
field of characteristic zero. There `TwistedSemisimple.movingDet_ne_zero`
makes the moving determinant nonzero, so `chartDiscriminant` equals it.

## Discriminants and positivity

On the source side `SourceData` supplies connected reductivity and finite
geometric outer order of $\alpha$. On the auxiliary side the twist
$\varphi$ is geometrically inner, so it has finite geometric outer order
by `GeometricallyInner.finiteGeometricOuterOrder`. A regular point carries
a regular model, which records that the point is twisted semisimple. Thus
`ArchOrbital.discriminant` gives on each side a nonzero moving
determinant equal to the trailing coefficient. Over an `RCLike` field the
local absolute value $|x|_F=\|x\|^{[F:\mathbb R]}$ of a nonzero element is
positive; with `N.nonzero` this gives $d>0$. The target root is then
$t_\delta=A_\delta>0$. Since `sourceRoot` is the square root of the
quotient of the moving determinant's absolute value by that of `N.det`,
splitting the square root gives $s_p>0$ and $d\,s_p=A_p$.

## Inner twists

`ArchOrbital.pinned_torus` takes a pinning automorphism whose group
automorphism is fppf locally inner. The inverse torus morphism acts on
characters by precomposition. Local innerness puts this root datum
automorphism in the Weyl group. Comparing its values on the roots with
the pinning permutation shows that it preserves the base.
`SplitPinning.eq_one_of_weyl_of_based` makes the character action
trivial, and characters separate morphisms of the split torus.

After base change to the algebraic closure a geometrically inner twist
composed with the inner adjustment of the norm chart is inner. Hence
the preceding argument applies to the pinned twist. Its differential on
the torus is the identity, so the quotient by the fixed space is zero
and the moving determinant is one (`ArchOrbital.moving_id`).
`ArchOrbital.inner_det` descends the equality by injectivity of the
field map, giving `N.det = 1` and hence $d=1$.

For a regular model `StableRepresentatives.full_torus` makes the entire
centralizer a torus in the geometrically inner case. Its connectedness
identifies the neutral inclusion with an isomorphism. `schemeCentralizer`
then identifies the two subgroups on rational points. Their relative
quotient is a singleton (`ArchOrbital.index_self`), giving $k_p=1$
(`ArchOrbital.inner_index`).

## Orbital integrals and the finite sum

For each source model `schemeCentralizer` supplies the inclusion and the
equivalence with the rational component quotient. Transporting
`Nat.card` across the equivalence gives the asserted count.
`RegularModel.commute` gives the commutation of the full centralizer
with the neutral subgroup needed by `centralizerIndex`. The twist and
its inverse act continuously on rational points, and smooth manifold
tests are continuous. With the stipulated `Components` data the index
theorem therefore gives the pushforward, vanishing when $\omega$ is
nontrivial on $Z$, and equality of the raw integrals after division by
the index. Multiplication by $A_p=d\,s_p$ gives $k_p^{-1} I_p=d(s_p O_p)$.

Finally distribute $t_\delta$ over the finite sum. For each term
`ArchOrbital.term` substitutes the last identity and cancels the
nonzero scalars $t_\delta$ and $d$. This also covers an empty set of
representatives.
