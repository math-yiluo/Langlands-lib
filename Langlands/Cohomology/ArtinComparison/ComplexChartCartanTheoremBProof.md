# Proof of Cartan's Theorem B on a complex chart

`complexChartCartanTheoremB` proves `ComplexChartCartanTheoremBStatement`. For a holomorphically convex open in the source of a regular complex point chart, the ordinary sheaf cohomology over the constants \(\mathbb C\) of every coherent module over the restricted holomorphic ring sheaf vanishes in every positive degree.

Holomorphic convexity yields an exhaustion by compact sets equal to their holomorphic hulls. The chart identifies these sets with fixed points of the scalar hull construction in affine coordinates. For each such compact, the graph construction embeds a neighborhood as a closed graph in a polydisc. It places the compact inside a real coordinate box. Coherence of the graph direct image and the compact-box induction give a finite generating row near the compact and allow every positive-degree cohomology class defined near it to be killed by shrinking its neighborhood. The cohomology comparison uses the action of constant complex functions.

The compact-exhaustion criterion applies to the countable increasing cover by the interiors. In positive degrees the adjacent cohomology restrictions vanish, since each smaller compact lies in the next interior. In degree zero `exists_sections_sub_of_hullExhaustion` makes the adjacent difference map on sections surjective. These two facts give positive-degree vanishing on the union using the complex of sections of an injective resolution. The identification in `analyticModuleToComplexSheaf_complexChart` gives the coefficient functor in the stated conclusion.

The graph, box, and approximation steps come from Henri Cartan's proof in *Séminaire Henri Cartan*, 1951–1952, exposé 19, §§2–5. [Numdam](https://numdam.org/item/SHC_1951-1952__4__A19_0/)
