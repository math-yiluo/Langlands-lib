# Descent of a discrete packet character through a derivative

The generator map of [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Proposition C.4.1 and Theorem C.4.3, pp. 172–175](https://arxiv.org/abs/2410.13504v3) shortens a block of length greater than two by two, or kills a block of length two. In the exchanged parameter of `SignOccurrence` these lengths are the Arthur dimensions. This module treats a discrete source and the component groups with the central relation imposed.

`BlockChange` gives a target parameter and Weil decomposition with empty paired part. Its embedding identifies the target indices with a specified subset of source indices. Each retained index keeps its base and acquires a specified length. We require that the new pairs of base and length determine the target block labels. The converse follows by taking the singleton `baseSupport` of the realized class and reading off the Arthur dimension. This also shows that isomorphic source blocks have the same index under `Discrete`.

Consequently the projection of block coordinates respects the source relations. `descends_iff` applies `BlockProjection.Respects.factor_iff`, using surjectivity for uniqueness of the character. `descendable_iff` writes the resulting test in the source indices. Missing generators must have value one, and the values must agree whenever the new pairs coincide.

* `remove_iff` deletes one index and keeps all other lengths fixed. Discreteness precludes collisions, leaving just the test for the deleted generator.
* `lower_iff` keeps all indices and shortens one length greater than two. The only possible new collisions are with predecessors of the same base and length exactly two less. The equality of character values on these pairs is precisely `JordanOrder.CanLower` under the length hypothesis.

These are criteria for a character to factor through the specified map. They do not assume or produce a Jacquet module or a transfer identity.
