# Pullback of logarithmic germs on split tori

`Langlands.Endoscopy.Weighted.LogGerm.logPullback` proves
[`LogPullbackStatement`](LogGerm.md). Let $\xi:A\to A'$ be a continuous
homomorphism between split torus point groups over a characteristic-zero
nonarchimedean local field $F$. Under `RootPullback` for the finite character
sets $S,S'$, composition with $\xi$ carries logarithmic germs for $S'$ to
logarithmic germs for $S$ and preserves each specified constant term.

The model is the proof of II.4.7(5), printed pp. 308–309, in C. Mœglin
and J.-L. Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), `moeglin-waldspurger-2016-twisted-stabilization-1`, PDF
SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
There the pullback exponents are twist orbit lengths or twice those lengths.
Here `RootPullback` supplies the power identities, the unit condition on the
exponents and preservation of independent families. The proof uses the
`GenericEq` convention of `LogGerm` for equality in general position.

## Comparing factors and root walls

For $\alpha\in S'$ write $x=b(\alpha)(a)$ and $m=m(\alpha)$. Then
$\alpha(\xi(a))=x^m$, with $b(\alpha)\in S$, $m>0$ and $|m|_F=1$.
As $a$ tends to one, $x$ tends to one by continuity of the finite product
of integral powers of the coordinates. Thus [`unitPowerNorm`](UnitPowerNormProof.md)
gives both identities near one
\[
 |\alpha(\xi(a))-\alpha(\xi(a))^{-1}|_F=|x-x^{-1}|_F,
 \qquad |\alpha(\xi(a))-1|_F=|x-1|_F.
\]
`compare_roots` intersects the neighborhoods for all $\alpha\in S'$.
The first identity gives equality of the logarithmic factors even where
the argument of the totalized logarithm is zero. Taking products gives
$u_{\boldsymbol\alpha}\circ\xi=u_{b\circ\boldsymbol\alpha}$ throughout
this neighborhood for every permitted family, including the empty family.

By the second identity, $\alpha(\xi(a))=1$ implies $b(\alpha)(a)=1$.
Hence points off the source root walls map off the target root walls near
one. Since $\xi$ is continuous and $\xi(1)=1$, any neighborhood witnessing
`GenericEq` on the target pulls back to a neighborhood of one. Intersecting
with the neighborhood above gives `GenericEq` on the source.

## Passing to spans and constants

A permitted family of positive length stays permitted and keeps its length.
The full generating set also contains the constant function $1$, fixed by
pullback. In both cases `pullback_span` extends the comparison of generators
by `Submodule.span_induction`. Zero pulls back to zero, and addition and
scalar multiplication preserve eventual equality. Thus for each $v$ in
the target span there is a $w$ in the corresponding source span with
$v\circ\xi=w$ near one.

For `IsLogGerm`, pull back generic equality with $v$ in `logSpan` and
substitute $w$. For `HasConstantTerm`, start with generic equality with
$c+v$ for $v$ in `positiveSpan`. The same argument gives generic equality
with $c+w$ for $w$ in the source `positiveSpan`. This transports the given
coefficient $c$ without any uniqueness assumption.
