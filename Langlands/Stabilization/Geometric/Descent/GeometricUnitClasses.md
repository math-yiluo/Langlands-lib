# Geometric multipliers of bounded lifts modulo central units

For the global semisimple grouping of Arthur, *A stable trace formula II. Global descent formulas*, §6, pp. 73–75, (6.2), consider a central quotient $q:G\to Q$ with induced kernel $i:Z\to G$. The homomorphism `geometricUnits` sends a rational central unit to its geometric point. Here the units are defined by membership of the image at every place outside $S$ in the given levels $K$.

For a commutative group of relative multiplicative type, `finite_geometric_torsion` bounds the geometric points killed by a nonzero natural number $n$. They are in the image of the torsion scheme, which is finite over the base field. After base change to the algebraic closure this gives a finite set of points.

Suppose $S$ contains the infinite places, the levels are hyperspecial outside $S$, and both rational lifts $x,y$ are bounded there. If $y$ is geometrically conjugate to $i(w)x$ for rational $w$, geometric conjugacy preserves boundedness. At each place outside $S$, $i(w)x$ and $x^{-1}$ commute and lie in compact subgroups. Thus $i(w)$ lies in a compact subgroup and centrality puts it in the level. This proves `unit_of_geometric_translation`.

For a geometric multiplier $z$ take $n$ equal to the geometric component order at $q(x)$. The rationality theorem `geometric_translation_pow` gives $w$ whose geometric point is $z^n$. Centrality and the power law for conjugacy make $w$ a multiplier between $x^n$ and $y^n$. These powers remain bounded. Hence the class of $z$ modulo the image of `geometricUnits` belongs to `powerClasses` for $n$.

`finite_geometric_translation_classes` fixes $x$ and allows all bounded rational $y$. It assumes finite generation of the central unit group. Applying the power index argument and the geometric torsion bound gives finiteness of the resulting set of multiplier classes.
