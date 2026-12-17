# Flatness of the normalization over the smooth curve

`flat_of_simultaneous` concerns a smooth morphism $p:X\to S$ with geometrically integral fibres, a flat surjection $q:Y\to X$ such that $Y\to S$ is a reduced curve family, and a simultaneous normalization $\xi:Z\to Y$. It proves that $q\circ\xi$ is flat. This is a consequence of `simultaneousNormalizationFibers`, `fiberwiseFlatness` and the following local argument over a field.

## The field case

For a smooth integral scheme $X$ of dimension at most one over a field, `dedekind_stalk` shows that each local ring is a Dedekind domain, allowing fields. Smoothness gives regularity, hence Noetherianity and integral closedness. The dimension of a stalk is bounded by that of $X$.

Let $f:Z\to X$ carry generic points of components to generic points, with $Z$ reduced and $X$ integral. `stalkMap_mul_eq_zero` adapts the generic point argument of `StacksFrontier.AlgebraicGeometry.Morphisms.Flat.DedekindBase` to an arbitrary integral target. Given a nonzero germ $b$ at $z$, choose a generic point $\eta$ generalizing $z$ where $b$ survives. A nonzero germ at $f(z)$ stays nonzero under generalization to $f(\eta)$ by integrality. There it is a unit, since the local ring is a field. Its image cannot annihilate $b$, by compatibility of stalk maps with generalization.

For $f=q\circ\xi$, birationality gives the generic point condition for $\xi$ and flatness gives it for $q$ by generalization lifting. Thus each stalk upstairs is torsion-free over a Dedekind domain, hence flat. This proves `flat_of_birational`.

## Passage to families

`familyMap` views a map to the total space as a map over the base. `familyMap_pullback` identifies its pullback with `normalizationBaseChange`, and `baseChange_square` supplies the cartesian square. On each residue fibre the pulled back cover remains a flat surjection. Its generalization lifting property bounds the dimension of the target by that of the source, which is one. The fibre of $Z$ is reduced by smoothness. The base change assertion of `simultaneousNormalizationFibers` gives birationality on that fibre, so the field case applies. Finally the smooth source is flat and locally of finite presentation over $S$, and the smooth target is locally of finite type there. These are the remaining hypotheses of `fiberwiseFlatness`.
