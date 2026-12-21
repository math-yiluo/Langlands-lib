# Isogenies on reductive models over a discrete valuation ring

`Langlands.GroupScheme.isIsogeny_of_generic` proves that a morphism of reductive group schemes over a discrete valuation ring is an isogeny if its generic fibre is an isogeny. This is a deduction from the Library's cocharacter criterion, lifting and conjugacy results, and fibrewise criterion for isogenies.

First suppose the base is Henselian with algebraically closed residue field. A special fibre cocharacter killed by the morphism lifts to a cocharacter of the integral source. Its composite with the morphism reduces to zero. Henselian conjugacy for homomorphisms from a split torus makes this composite conjugate to zero and hence zero. On the generic fibre the cocharacter must vanish by finiteness of the isogeny. Generic fibre injectivity for maps from a flat scheme to a separated scheme now shows that the lift is zero. Thus the special kernel is finite by the cocharacter criterion.

The two Lie dimensions agree generically by the isogeny and each is constant across the base by local constancy of Lie rank on a connected spectrum. Hence the special fibre map is an isogeny by finiteness of its kernel and equality of dimensions. These two fibres exhaust the spectrum, so the fibrewise isogeny theorem for reductive groups applies.

Finally the fixed uniformizer construction supplies a faithfully flat local extension to a Henselian discrete valuation ring with algebraically closed residue field. Its generic fibre factors through the original generic point. Apply the preceding argument after this extension and descend the isogeny by fpqc descent.
