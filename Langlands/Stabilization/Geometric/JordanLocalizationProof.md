# Comparing Jordan decompositions in one representation

`Langlands.Stabilization.Geometric.jordanLocalization` proves
`JordanLocalizationStatement`. Take a faithful matrix representation
$\rho$ of $C$ using `exists_mono_matrixRepresentation`. Extend it to $K$
and restrict along the inverse of the localization isomorphism to obtain
$\tau$ on $D$. The pullback functor preserves monomorphisms, and composing
with the two isomorphisms on the source and target preserves this property.
Thus $\tau$ is injective on rational points. Its matrix at $\ell(z)$ is
$\rho(z)$ with entries mapped into $K$, by the base change formula for a
geometric rational point and cancellation of the localization isomorphism.

Write $x=sy$ using the first given decomposition. Let $A=\tau(\ell(s))$
and $B=\tau(\ell(y))$ act on column vectors. The equivalence
`Component.semisimple_iff` gives semisimplicity of the action of $\rho(s)$.
Since $F$ has characteristic zero and is therefore perfect,
`BaseChange.isSemisimple_toLin'_map_iff` then gives
semisimplicity of $A$. Mapping the nilpotent matrix $\rho(y)-1$ first to
matrices over $K$ and then to endomorphisms gives nilpotence of $B-1$.

Commutativity yields an additive Jordan decomposition
$$AB=A(B-1)+A.$$
Here $A(B-1)$ is nilpotent and commutes with $A$. Uniqueness of the additive
semisimple part gives $A$ as the semisimple part of $AB$. The second given
decomposition, via `Component.HasSemisimplePart.linearAction_eq`, identifies
the same part with $\tau(t)$. Injectivity gives $\ell(s)=t$.
