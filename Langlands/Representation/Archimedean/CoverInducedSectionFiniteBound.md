# Finite derivative bounds for continuous maps on normalized sections

The map `coverInducedSectionWordMap` collects the compact right derivative
words as a tuple in a product of supremum norm spaces. Its induced topology
on normalized sections is `coverInducedSectionTopology`.

A continuous linear map into a normed space defines a continuous seminorm
by taking the norm of its value. The seminorm bound for an induced product
topology controls this seminorm by a constant times the supremum of finitely
many coordinate seminorms. The supremum is the norm of the tuple restricted
to those coordinates.

The lemma `exists_coverInducedSectionFiniteBound` gives the derivative
estimate used in induction in stages when the Levi map is given as a
continuous linear map on normalized sections.
