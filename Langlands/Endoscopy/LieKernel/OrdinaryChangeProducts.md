# Restriction and transport of the norm signs

These lemmas compare the product defined in `OrdinaryChangeNorm` on the root sets that occur in an ordinary diagram. `NormSigns.coe_product` writes its complex value as the product of complex signs by mapping the finite product out of the unit group.

For a Galois-stable inclusion `S ⊆ R` of stable finite sets, `product_sdiff` shows that the products for `R \ S` and `S` multiply to that for `R`, with the same function on the lattice. On stable sets membership of an orbit is tested on its chosen representative. This gives a disjoint partition of the symmetric orbits.

`product_congr` compares two lattices related by a Galois-equivariant additive equivalence matching the two finite root sets. It assumes stability on the source, agreement of the two functions under transport on those roots, and equivariance of the target function there. The equivalence induces an injection on orbit quotients that maps the selected symmetric orbits onto the target ones. The image of a representative may differ from the target representative by a Galois element. Conjugating a witness of the norm condition by that element transports the condition and its argument together. Applying the inverse gives the converse, so each sign is preserved.
