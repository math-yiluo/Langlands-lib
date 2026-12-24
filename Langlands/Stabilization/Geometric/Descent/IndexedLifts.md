# Orbital measures on the unipotent indices

The passage from Arthur, *A stable trace formula I. General expansions*,
§2, (2.4) and (2.6), to *A stable trace formula II. Global descent
formulas*, §1, (1.4), uses orbital measures on the unipotent classes
of a descendant. `UnipotentIndices.Ratios` records one quotient measure
for each chosen rational representative on component $l$ and a nonzero
ratio realizing its distribution in the specified basis. The representatives
have semisimple part $1$. Their construction uses unipotent boundedness
and inclusion of the archimedean places in $S$.

`Ratios.lifts` uses the membership of each orbital label in the unipotent
block at $l$. Given hyperspecial levels outside $S$ in this component,
the rational unipotent ratio comparison and triviality of the central
character on bounded elements outside $S$, `Ratios.normalize` applies
`RationalOrbit.normalizedLift_exists` to each representative. It keeps
the orbital class, the underlying measure and the ratio.

For any normalization of these lifts, dividing by the semisimple part
leaves the chosen rational point unchanged (`normalized`). The equality
of tagged points then identifies the normalized point with the localization
of that representative (`point`). Conjugacy of two such points forces
equality of their indices by `UnipotentIndices.eq_iff`, giving `distinct`.
