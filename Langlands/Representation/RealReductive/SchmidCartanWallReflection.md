# The Weyl orbit over a Cartan wall

The definition `schmidCartanWallWeight` pairs a real orbit vector with a
vector in the wall and multiplies the pairing by \(i\). This models the
restriction of an imaginary compact Cartan weight after identifying real
forms and vectors by a Weyl-invariant inner product.

The theorem `schmidCartanWallWeight_eq_iff` identifies the wall fibers for
an injectively indexed orbit of constant norm whose reflection acts by
the given permutation. Equality on the wall says that the difference of
the two orbit vectors lies in the normal line. For distinct vectors this
difference spans the normal line. Mathlib's `Submodule.reflection_sub`
then exchanges the equal-norm vectors by reflection in the wall. In the
converse direction the orthogonal projection formula for reflection
shows that reflection changes the vector by an element of the normal
line. This gives the fiber hypothesis of
`schmidSplitCartanExpansion_eq_numerator_of_wall`.

The geometry gives the pairing of the regular Weyl exponents at the wall
in the boundary calculation of Lemma 26.
[Harish-Chandra, *Discrete Series for Semisimple Lie Groups I* (1965),
§13, pp. 270–271.](https://doi.org/10.1007/BF02391779)
