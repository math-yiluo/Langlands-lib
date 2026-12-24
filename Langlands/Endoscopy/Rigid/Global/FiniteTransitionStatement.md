# Compatibility of distinguished finite rigid classes

For a number field $F$, fix embeddings of its algebraic closure into the
chosen local algebraic closures. Let $i\leq j$ be admissible indices
for this system. Thus the field and the finite set of places can both
grow, and the exponent at $i$ divides the exponent at $j$.

`FiniteTransitionStatement` asserts that every distinguished class at
$j$ maps to a distinguished class at $i$. Here `LevelH2.down` is induced
by the map on geometric points dual to `Index.inflate`. On characters
one pulls back the Galois coordinate along the quotient map and extends
by zero at the new places. Both cohomology groups use the absolute
Galois group of $F$.

The assertion combines two compatibilities in T. Kaletha, *Global rigid
inner forms* (2018), §3.3, in the discussion leading to the inverse
limit band. One changes the exponent by divisibility and enlarges the
field and set of places at fixed exponent. After inflation to the
absolute Galois group and passage to geometric points the comparison
can be stated with a single transition on coefficients. In this
formulation `LevelH2.IsDistinguished` uses the cup product obtained
from the arithmetic Tate components with full idèles as in
`TateCanonical`. The module states this compatibility and leaves its
proof open.
