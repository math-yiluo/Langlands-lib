# Proper terms evaluated on matching stable classes

This module relates the auxiliary terms of Arthur, *A stable trace formula I*, (7.11) to stable classes on finite sets of places, using the individual comparison of *A stable trace formula III*, (9.2) on the auxiliary groups.

For each proper class, `Link.Matching x` records a level and a pair of tensors related by `IsTransferAt`, with projected source equal to $x$. The coverage and transfer hypotheses in `Link.valid` give such a pair for every $x$. The level may depend on the proper class and on $x$.

`Diagram.Auxiliary` specifies the geometric models at all these target levels, the regular kernel equalities and the span comparisons from `DiscreteOrbital`. `Auxiliary.Vanishes` requires the individual stable comparisons on their unstable tests at the shifted radii. Under these hypotheses, `sliceNull` checks the generators of the auxiliary kernel. Each null tensor restricts to a geometric unstable test, on which the grouped slice vanishes by `OrbitalSlice`. Summation gives `lowerNull`.

`value` and `sliceValue` evaluate the descended distributions on the geometric stable class of a matching target tensor. The matching lemmas for the quotient transfer identify these values with the recursive evaluations on the adelic source (`value_eq`, `sliceValue_eq`). Thus the scalar is independent of the matching pair, including its level. Summing over grouped labels at fixed class gives `hasSum_sliceValue`. Summing over proper classes with elliptic weights gives `hasSum_value`, and the slice itself has the finite formula `properSlice_eq` over the active classes.

The results require the given system of transfers, geometric comparisons and individual vanishing. They do not prove these inputs or the identity of the endoscopic and ordinary traces.
