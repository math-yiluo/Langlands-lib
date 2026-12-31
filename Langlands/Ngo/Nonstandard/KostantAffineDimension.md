# Counting coordinates of a split affine Hitchin base

This is a finite-field application of the dimension calculation in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 4.13.1 and Corollary 6.3.6. It connects the count of sections of line bundles to the number of variables in an arbitrary polynomial affine space representing the section functor.

## Point count

`affinePoints` uses `Spec.homEquivAlgHom` and evaluation on the variables to identify ground-field points with coordinate tuples. For a line bundle on a proper scheme over the field, `linePoints` identifies sections pulled back along the identity with sections of the original bundle. It then uses the identification with degree-zero cohomology, finite dimensionality and a basis to obtain tuples of length $h^0$.

For a linear presentation by a finite family of line bundles, `coordinate_count` evaluates the representing isomorphism on the identity test scheme. The curve family over this point is canonically the curve. The two descriptions of the same set of points give powers of the cardinality of the field. This cardinality exceeds one, so the number of affine coordinates equals the sum of the $h^0$ values. No linearity of the representing isomorphism is required.

## Split Kostant presentations

`SplitPresentation` asks for one copy of the weighted power of the twisting bundle per basis vector of each Kostant grade. Summation by grade gives `card_eq_dimension`. For two such presentations of equal rank and a proper negation-stable root subsystem, `image_bound` applies `subsystem_gap` to the two coordinate counts. Writing a morphism over the field as a polynomial map gives `LeviImage.Parametrized` at every image point with deficit at least the twisting degree. This holds under the good characteristic hypotheses for both pinnings and the degree hypotheses of `subsystem_gap`. The construction of the presentations and the covering of the exceptional locus by such images are left as geometric hypotheses.
