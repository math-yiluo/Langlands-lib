# Simultaneous normalization of curves

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), p. 91, Definition 5.1.1, introduces the following two sets of
conditions. The ambient family and the map to it are recorded separately.

* `Langlands.AlgebraicGeometry.IsReducedCurveFamily y` says that
  $y:Y\to S$ is projective and flat and that each residue-field fibre is
  reduced of Krull dimension one. Projectivity uses a closed immersion into
  the projective bundle of a finite type quasi-coherent module. Dimension
  refers to the dimension of the fibre as a whole.
* `Langlands.AlgebraicGeometry.IsSimultaneousNormalization y ξ` says that
  $\xi:Z\to Y$ is proper and birational, $y\xi$ is proper and smooth, and
  $\xi$ is an isomorphism over one open $U\subseteq Y$ whose inverse image
  in each fibre of $y$ is dense. Birationality means a bijection on component
  generic points and isomorphisms on their local rings.

For $t:T\to S$, `normalizationBaseChange y ξ t` is the induced morphism
$Z\times_S T\to Y\times_S T$ acting by $\xi$ on the first factor and by
the identity on the second.

## Fibre comparison

`Langlands.AlgebraicGeometry.SimultaneousNormalizationFibersStatement`
formulates the following consequences, useful for the moduli interpretation
on pp. 91–92. Under both predicates above,

1. $\xi$ is finite.
2. Every base change of the pair satisfies `IsSimultaneousNormalization`.
3. For every geometric point of $S$ the induced morphism satisfies
   `IsCurveNormalization` from `Langlands.AlgebraicGeometry.CurveNormalization`.
   In particular it has normal source and an isomorphism open dense on both
   sides.

These are derived assertions. In the second assertion the ambient family
predicate is separate, since reducedness of residue-field fibres by itself
need not persist after field extension. In the last assertion smoothness
gives normality over the geometric point. One still has to exclude
components of the smooth fibre mapping entirely into the exceptional locus.
The density hypothesis in Definition 5.1.1 only concerns $Y$.
