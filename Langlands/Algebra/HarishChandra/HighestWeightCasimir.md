# The Casimir on a highest-weight vector

`SortedWeightBasis.positiveWeightSum` sums the adjoint basis weights that have positive real value at the chamber element. In `SortedWeightBasis.lift_casimir_apply_of_highestWeight`, the invariant symmetric form \(B\) represents the highest weight \(\nu\) by a Cartan vector \(Y_\nu\). The Casimir acts on the highest-weight vector by \(\nu(Y_\nu)+\operatorname{positiveWeightSum}(Y_\nu)\).

The proof expands the Casimir in the adjoint basis and its \(B\)-dual basis. Invariance makes the two weights in each dual pair opposite. When the dual weight is positive, the corresponding term annihilates the highest-weight vector. When the original weight is positive, commuting the two factors gives a Cartan bracket representing that weight. The zero-weight terms recover \(\nu(Y_\nu)\) by the basis expansion of \(Y_\nu\).

This is the highest-weight computation in Knapp, *Representation Theory of Semisimple Groups* (1986), Lemma 12.28, printed p. 463, before completing the square with the half sum of positive roots.
