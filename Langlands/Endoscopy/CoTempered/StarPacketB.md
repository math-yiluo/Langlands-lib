# The odd-multiplicity step on a packet table

`StarPacketBStatement` specializes AGIKMS §7.5 to the family in `StarPacketFamily`. It is conditional on the Jacquet criterion, the odd-multiplicity rule, the case (b) comparison and gamma multiplicativity. The table supplies the top derivatives and, at odd multiplicity with vanishing top power, the realization of the previous derivative. The starting occurrence is fixed by its assigned Aubert row.

The lifting hypothesis applies only to the actual derivative of order $m-1$ with the block multiset `residualB`. `StarLiftB` identifies its new occurrence by another assigned row, in the same range of packet presentations. It preserves the GL label and its type, the tempered residual member and generator. The dimensions of the Weil names must agree on the smaller parameter. When the GL block is of the same type, one needs the two marked realizations of Lemma 7.1.3 and the ambient derivative in the exceptional odd case. `StarChangeB` records the two parameter decompositions from §7.5 and Corollary C.5.2 in which the same pair of end weights is removed.

The conclusion is the `Smaller` alternative for the original family. This includes strict decrease of the inducing dimension and implication of the required scalar equation by the smaller one. The existence of the lifts and of the derivative realizations is a separate input.
