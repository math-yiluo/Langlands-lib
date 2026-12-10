# Gluing finite generating rows across a complex box face

Suppose two finite rows generate a sheaf of modules near the two slices
of a box. On a neighborhood of the face, assume each row is a linear
combination of the other with analytic coefficients. The theorem
`hasFiniteGeneratorsNear_of_box_relations` constructs a generating row on
a neighborhood of their union.

The matrices of coefficients define a transition between the two
zero-padded rows. Analytic factorization supplies a unit matrix near
each slice whose action on the corresponding padded row gives matching
sections. Multiplication by the inverse expresses each original
generator in the transformed row. The compatible generating rows glue
as sections on the union of the smaller neighborhoods.

`exists_sections_sub_of_box_combination` applies additive splitting to
the finitely many coefficients expressing an overlap section. Taking the
same combination of the generators on each side gives two sections whose
difference restricts to the prescribed section.

[Cartan, exposé 19, §2, printed pp. 19-6–19-8](https://numdam.org/item/SHC_1951-1952__4__A19_0/)
