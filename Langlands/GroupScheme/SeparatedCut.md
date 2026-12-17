# Restricting the action along a separated open and its complement

`Langlands.GroupScheme.SchemeAction.SeparatedCutStatement` concerns a
finite type scheme $X$ over a field $k$ with an action of a group scheme
$G$ over $k$. Let $U$ be `stableSeparatedOpen` for the structure map of
$X$, defined by removing the closure of the first projection of the
boundary of the relative diagonal.

* The inverse images of $U$ under the action and the second projection
  agree as opens of $G\times_k X$. This is `IsInvariantOpen`.
* Assume in addition that $G$ is smooth. If $i:Z\to X$ is any closed
  immersion with $Z$ reduced and image $X\setminus U$, there exists an
  action on $Z$ satisfying $i(gz)=g\,i(z)$ on points valued in every
  $k$-scheme.

This is an auxiliary geometric statement for the finite type scheme
case of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.1.6,
p. 138. A dense separated open preserved by the action allows the count
to be decomposed into a separated part and a smaller closed part.

The construction uses the base change assertion of
`Langlands.AlgebraicGeometry.StableSeparatedOpenStatement`. The projection
$G\to\operatorname{Spec} k$ is universally open. Both the second projection
and the action exhibit $G\times_k X$ over $G$ as the base change of $X$,
since $(g,x)\mapsto(g,gx)$ is an isomorphism over $G$. Thus both inverse
images are the canonical open for the first projection. The composite
$G\times_k Z\to G\times_k X\to X$ lands set-theoretically in the
complement. Smoothness over $Z$ makes the source reduced, so the map
factors through $i$. The action laws follow by cancellation of $i$.
