# Complete rational parabolic charts from an integral torus

`LocalParabolics.nonempty_of_integralTorus` is a consequence of the rational
cocharacter descriptions of parabolics and the integral Iwasawa covering in
`LocalVertices`. It applies in either characteristic. Suppose $i:M\to G$
is a rational Levi embedding in a connected reductive group over a local field,
and $B$ is an integral model of $G$ with connected reductive special fibre.
Let $T\subset M$ be maximal and let $U$ be an integral torus with generic
fibre identified with $T$. Assume there is a homomorphism $U\to B$ inducing
$T\to M\to G$. No maximality on the special fibre is used here.

For each rational parabolic $p:P\to G$ with a Levi $l:M\to P$ satisfying
$lp=i$ in diagrammatic order, `parabolicDynamic` gives a defining cocharacter.
`IsRationalLeviSubgroup.exists_centralCocharacter_of_dynamicParabolic`
replaces it by a central cocharacter of the specified $M$ with the same
parabolic image. The central cocharacter factors through $T$ by
`IsCentral.exists_factor_of_isMaximalTorus`. Smoothness and affineness of
$U$ give it the structure of an integral model, so `torusModelCocharacter`
extends the factored cocharacter over the integers. Composing with $U\to B$
and using the generic fibre square gives the defining cocharacter in $G$.
The isomorphism of the generic fibre transports the represented parabolic
functor, and `LocalParabolic.ofCocharacter` gives $P(F) B(\mathcal O_F)=G(F)$.

Finally `localVertices` applies to these coverings and the initial Levi
presentation. It enumerates the finite nonempty set of subgroup images and
chooses one chart per image. This gives distinctness and completeness as
subgroup functors, including when $M=G$.
