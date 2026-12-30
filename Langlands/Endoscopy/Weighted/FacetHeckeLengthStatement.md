# Length and parameters of products

The definitions in `FacetIwahoriHecke` count and weight the walls separating
a regular base position \(c\) and its image. `Transport.crossingWalls` names
the set being counted. A wall containing an endpoint is excluded.

`Transport.LengthRulesStatement` collects four consequences of this description
used in the Iwahori–Hecke presentation. Suppose that only finitely many walls
separate any two positions and that each motion in the common Iwahori–Weyl
group sends walls to walls.

* If no wall separates both \(m^{-1}c\) from \(c\) and \(c\) from \(nc\),
  the length of \(mn\) is the sum of the two lengths.
* Right multiplication by an element of length zero preserves length.
* Right multiplication by a simple reflection raises or lowers length by one.
* If motions also preserve the parameter of each wall, then
  \(q_{mn}=q_m q_n\) whenever the lengths add.

These are internal geometric implications. The hypotheses allow the same
rules to be used before choosing a field realization or a Haar measure.
