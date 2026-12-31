# Characters on the tangent space of a wall

The normal line of an adjacent wall gives the exponents that can occur in a one-variable presentation. `Wall.generator` intersects this line, pulled back through the realization, with a full lattice. For a nonzero normal, choose a basis coordinate nonzero on its inverse image. That coordinate is injective on the line and integral on the lattice. This embeds the intersection in the additive group of integers, so it is cyclic. The zero line and trivial intersection allow the zero generator.

`Wall.Tangent v` consists of real linear forms annihilating the normal `v`. The unitary exponential attached to a lattice point restricts to a character `Wall.frequency` on this space. It is multiplicative under addition and real analytic by composition of linear maps and the complex exponential.

`Wall.same_line` shows that two exponents with equal restricted characters differ along the normal. Otherwise a real linear form vanishing on the normal separates their difference from zero. Scaling it to take value π on that difference makes the ratio of the characters equal to −1.
