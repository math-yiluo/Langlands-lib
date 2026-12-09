# Transport of the regular torus measure on a Levi slope chamber

Ambient regularity implies regularity in every block. The product
coordinates of the ambient torus therefore give a map from its regular
points to the tuple of regular block torus points. On the slope chamber,
this map identifies the ambient chamber with the tuples in the ordered
regular Levi chamber.

`compactJacquetTorusMeasure` assumes that the measure on the ambient torus
maps to the product of sigma-finite measures on the block tori. Restrict
each torus measure to its regular points and pull it back along the
subtype inclusion. The ambient measure on the slope chamber maps to the
product of the regular block measures restricted to the block chamber.

The proof uses the same tuple of full torus coordinates for both measures.
The images of the two chambers in those coordinates coincide. On the block
side, `Measure.pi_map_pi` and `Measure.restrict_pi_pi` identify the measure
obtained by including the regular points into the full torus product.
The rule for restricting a pushforward then gives equality of the two
chamber measures in the full product. The inclusion of the regular block
tuples is a measurable embedding, so its pushforward is injective.

The contracting chamber is the region \(M_c^+\) of Laurent Clozel,
*The fundamental lemma for stable base change*, Duke Mathematical Journal
61 (1990), §2.1, pp. 259–262. The measure transport follows from the torus
product equivalence and the restriction and product measure identities.
