# The Levi cut out by the ambient height condition

The height groups for the ordinary Levi terms of J. Arthur, *A stable
trace formula I. General expansions*, §1, pp. 13–14, and §2, pp. 30–34,
use the rational characters of their respective groups. This comparison
constructs the maps needed to induce a quotient measure from a source
component into the parabolic integral on the target component.

For a Levi embedding $m:M\to G$ and a component $i$,
`GlobalLeviEmbedding.ambientLevi` is the intersection of the image of the
full product of Levi groups with the height subgroup of the target. It
is closed by the closed embedding of the full product. On a subgroup
equal to this intersection `recover` takes the unique preimage in the
full product of Levi groups. Injectivity of the product embedding proves
the group law. `recover_eq` states that the image of this preimage is the
original point.

`Center.comparison` first identifies the two place sets by the supplied
equality. It restricts the height map to the ambient Levi. Composing with
the subgroup inclusion recovers the original closed embedding, hence
the restriction is a closed embedding. The other map, from the ambient
Levi to the full source product, is injective and recovers every source
height element. On diagonal points the comparison is the rational point
map of $m$.

`LeviInduction.parabolicOfLevi` uses this comparison for any given
`ParabolicFactors` whose Levi subgroup is the indicated intersection.
The series has semisimple factor $1$, so the rational point equation is
exactly the equation for the source unipotent factor. The remaining
parabolic factors and their measures are inputs.
