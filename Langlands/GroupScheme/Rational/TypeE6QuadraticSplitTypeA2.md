# A type A₂ subgroup in the quadratic splitting argument

`TypeE6QuadraticSplitTypeA2Statement` concerns a simply connected anisotropic E₆ group over an infinite field that splits over a quadratic Galois extension. It gives an actual simply connected closed subgroup over the ground field. The subgroup has a split pinning with numbered Cartan matrix of type A₂ over that same quadratic extension.

`IsAnisotropic.exists_quadraticSplit_typeA2_subgroup_of_cartanFace` gives the
same conclusion for a simply connected anisotropic group with two selected
simple roots whose Cartan submatrix is A₂. Choose a ground-field maximal
torus that splits over the extension and transport the selected roots to a
split pinning with that torus. Rational independence of the simple roots
gives an integral cocharacter pairing zero with the two selected roots and
positively with every other simple root. Its centralizer descends because
negation preserves the centralizer. The descended group is reductive by
field extension reflection. Its actual derived subgroup after base change
is the derived subgroup of the split centralizer. The derived Levi pinning
identifies its simple roots with the two selected vertices, giving type A₂.
Simple connectedness follows over the splitting field and descends to the
ground field.

The E₆ result takes vertices `0` and `2` as the two selected roots.

This constructs the subgroup used in Platonov and Rapinchuk, *Algebraic Groups and Number Theory*, §6.6, Theorem 6.26, p. 353, and §6.8, Lemma 6.31, p. 380. [Chapter 6](https://www.sciencedirect.com/science/article/pii/S0079816908620711)
