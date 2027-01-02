# Shifting a supported dual along one central direction

Let $G$ be a Hausdorff, locally compact, totally disconnected,
$\sigma$-compact group. Suppose a `Cover S T U` of support conditions
is given and $W$ is equivalent to the intersection of $S$ and $T$. Let
$z$ be central and suppose `S.Ray` holds for $z$ and `T.Ray` for $z^{-1}$,
in the sense of [the one-sided support construction](SupportedDualRay.md).
Write $D_S$ for the supported dual and $B$ for the sum of the two
one-sided functors. Derived functors are calculated on the opposite of
the full smooth category, with carrier universe $\max(u,v)$ when $G$ has
universe $u$.

The module proves that on finite-length inputs $R^0 D_W$ is zero and
constructs a natural isomorphism
$$
R^{n+1}D_W \simeq R^n D_U \qquad(n\ge 0).
$$
The result combines the [support sequence](SupportedDualCover.md) and
the [connecting isomorphism on resolutions](../../Cohomology/RightDerivedFunctorShift.md).
The additional argument is the construction of an annihilator on each
finite-length input by the descending chain condition.

## A natural annihilator

Fix $X$ of finite group-algebra length. Among all natural endomorphisms
$a$ of the identity on smooth representations such that $B(a_Y)$ is an
isomorphism for every $Y$, take one for which $A=\operatorname{im}(a_X)$
is minimal by inclusion. The identity qualifies, and existence of a
minimal image follows from the Artinian property of $X$ over the group
algebra.

If $A$ is nonzero, it has finite length and hence has an irreducible
quotient $q:A\to C$. By `Langlands.Renard.Smooth.centralCharacter`, $z$
acts on $C$ as a nonzero scalar. Let $c$ be its reciprocal. The natural
endomorphism $b=1-c\rho(z)$ kills $C$ and becomes invertible under $B$
by `Ray.middle_isIso`. Naturality at $A\hookrightarrow X$ shows that the
image of $b_X a_X$ is $b_A(A)$ inside $A$. Minimality forces equality
with $A$, so $b_A$ is surjective. Naturality at $q$ gives $q b_A=0$,
contradicting the nonzero quotient. Thus $a_X=0$.

## Passage to derived functors

Apply `isZero_rightDerived_of_annihilator` to the opposite natural
endomorphism. This gives $R^n B(X)=0$ for all $n$. The diagonal map from
$D_W$ to $B$ is mono on all terms, giving `Ray.isZero_zero`. The complex
$D_W\to B\to D_U$ is short exact on ambient projectives, hence on
injectives of the opposite category. The connecting map is therefore
invertible after restriction to the opposite finite-length subcategory,
by vanishing of $R^n B$ and $R^{n+1}B$ there. `Cover.shiftIso` uses its
inverse. The choices in the annihilator argument serve only to establish
vanishing and do not enter the natural transformation.
