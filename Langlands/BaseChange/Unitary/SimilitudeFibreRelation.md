# The stable base class of a twisted orbit

`SimilitudeFibreRelation` packages three properties used to compare orbital
values. Stably conjugate base points have equal fibres, a fibre contains every
rational orbit it meets, and intersecting fibres have stably conjugate bases.
For ordinary conjugacy these follow from scalar extension and transitivity.

In the twisted case the ordered norm of a twisted conjugate is an ordinary
conjugate because the action has trivial iterate at the given degree. For
uniqueness, project geometric Weil points to a single geometric factor. More
precisely, an embedding of the extension field into the algebraic closure of
the coefficient field induces a map out of their tensor product that splits
inclusion of the second factor. Applied to points, this splits the Weil unit
and carries a conjugator between diagonal images to one between the original
geometric points. These arguments are internal consequences of the definitions
in `SimilitudeGlobalTests`.
