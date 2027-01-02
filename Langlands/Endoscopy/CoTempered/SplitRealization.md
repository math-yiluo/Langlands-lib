# Realizing a count by splitting the induced representation

`SplitRealizationStatement` concerns the choice of summands in the application of the scalar relation of AGIKMS, Corollary 6.5.2 and §7. It is an internal consequence of the occurrence and operator definitions in `Classification.LocalIntertwining`.

Fix a presentation `p` of a key `x`. Assume that the target packet is multiplicity free and that the operators are compatible at `x`. Then for every count `N` of `p`, `Realizes p N` is equivalent to the existence of a splitting of each induced representation indexed by the residual support, with the labels prescribed by `N`.

Compatibility supplies the pairing restriction for some count. The point is that one can use a different splitting, for instance the one used for an integral diagram, without asking afresh for the pairing restriction on its matching of occurrences. This statement leaves the construction of the splitting and compatibility as hypotheses.
