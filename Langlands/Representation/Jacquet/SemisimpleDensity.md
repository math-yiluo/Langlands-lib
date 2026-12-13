# Simultaneous interpolation from coinvariants

Let $V$ be a semisimple representation of a group $G$ over a field. Suppose $V$ has a linear functional invariant under a subgroup $U$ whose $G$-translates separate vectors. For example, evaluation at the identity has this property in a principal series induced from a character trivial on the unipotent radical.

`Langlands.Jacquet.SemisimpleDensity` asks when one group algebra element sends each member $x_i$ of a finite tuple to a prescribed $y_i$. It suffices that, for every $g$ in $G$, one group algebra element sends the $x_i$ to the $g y_i$ modulo the $U$-coinvariant relations. The element may depend on $g$ but must work simultaneously for the whole tuple.

This is an algebraic criterion derived from the projection argument for Jacobson density (compare Mathlib's `jacobson_density`). It isolates the last step of a Fourier image argument motivated by Silberger, *Introduction to Harmonic Analysis on Reductive p-adic Groups* (1979), §5.5.3, Lemma 5.5.3.4, pp. 348–349.
