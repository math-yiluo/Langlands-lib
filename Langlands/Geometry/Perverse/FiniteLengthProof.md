# Finite length by induction on closed subsets and generic rank

`finiteLength` proves the induction form of Beilinson, Bernstein and Deligne,
*Faisceaux pervers* (1982), Théorème 4.3.1(i), pp. 112–113. Take a finite
type scheme over a finite field or its algebraic closure, with $\ell$
different from the characteristic. Let $P$ be any property of middle
perverse sheaves that holds for zero and simple objects, is invariant under
isomorphisms and passes from the ends of a short exact sequence to its
middle term. The goal is to show $P$ for every object.

## Restriction and simple objects

Let $J$ be an exact functor between abelian categories, with fully faithful
adjoints $L\dashv J\dashv R$. Suppose that $P$ holds on its kernel. If $JK$
is simple, form the images

$$
 A=\operatorname{im}(LJK\longrightarrow K),\qquad
 B=\operatorname{im}(A\longrightarrow RJA).
$$

Full faithfulness and the triangle identities make the two arrows inside
the images invertible after applying $J$. Since $J$ is exact, $A\to K$ and
$A\to B$ also become isomorphisms. Now $B$ embeds in $RJA$ and is a
quotient of $LJK$. Adjunction therefore kills all maps from the kernel of
$J$ to $B$ and all maps in the reverse direction. Thus `NoBoundary.simple`
makes $B$ simple because $JB\cong JK$. The kernel of $A\to B$ and the
cokernel of $A\to K$ are killed by $J$, so two short exact sequences give
$P(K)$.

More generally `localization_step` reduces the proof to a short exact
sequence with middle term $K$ whose two ends survive restriction. Indeed,
if $P(K)$ fails then $JK$ is nonzero. For every nonzero monomorphism
$Y\to JK$ take the image of the adjoint $LY\to K$. The monomorphism factors
through the restriction of that image, so this restriction is nonzero.
If the cokernel of the image inclusion also survives, the short exact
sequence case gives $P(K)$. Otherwise $J$ sends the image inclusion to an
isomorphism. The original monomorphism is then the composite of the
invertible adjunction unit, an epimorphism and this isomorphism. Hence it
is invertible. Thus $JK$ must be simple, giving the contradiction above.

## Rank and support

On a nonempty reduced scheme choose a smooth irreducible affine open $U$
by `genericLissity`. It need not be dense in the whole scheme. Induct on
$\rho(K)=\operatorname{genericRank}(K|_U)$, keeping $U$ fixed. In each step
shrink to a nonempty affine open $V\subseteq U$ on which the object has
lisse cohomology. Apply the preceding
argument to restriction to $V$ using `openHeart`. Any subobject or quotient
that survives on $V$ has positive rank on $U$. Indeed, rank zero persists
under shrinking by the geometric stalk comparison, hence gives vanishing
on some nonempty open of $V$ by `genericRank_eq`. This contradicts
`lisseBoundary` because restriction preserves monomorphisms and
epimorphisms. For a short exact sequence with ends $A,B$ surviving on
$V$, exactness of restriction to $U$ and `genericRank_eq` give
$\rho(K)=\rho(A)+\rho(B)$. Both terms are positive, so both are strictly
smaller than $\rho(K)$.

The kernel of each such restriction consists of objects supported on the
proper closed complement. Noetherian induction on the underlying closed
subsets handles them using their reduced closed subschemes. By `closedHeart`,
closed direct image preserves simplicity and gives all objects with the
specified support. It preserves short exact sequences by `heart_shortExact_iff`
and triangulatedness of the right adjoint of derived pullback. Therefore $P$
can be pulled back along closed direct image in the induction step. On the
empty scheme all objects vanish by stalk detection. Finally, the vanishing
ideal of the entire underlying space defines a reduced closed subscheme
whose image contains every support. Applying `closed_step` to this
immersion gives the result for arbitrary schemes in scope, including
nonreduced schemes.
