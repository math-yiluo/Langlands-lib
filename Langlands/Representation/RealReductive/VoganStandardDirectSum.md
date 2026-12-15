# Standard induction and finite direct sums

Let $Q$ be a theta-stable parabolic. Suppose the pair module $W$ of its Levi is a finite direct sum of $Z_a$. For any choices of standard inductions $X$ of $W$ and $Y_a$ of $Z_a$ with common input and common output carrier universes, `standard_directSum` proves that $X$ is a direct sum of $Y_a$.

First trivialize the determinant lines in the witnesses for standard induction. The map `twistMap` transports each inclusion through the two corresponding linear equivalences. It still intertwines both actions because the determinant scalar and the trace summand are common to all inputs, and the Lie action is pulled back by the same projection. Applying the trivialization of the target identifies the new sum map with the old sum map after the coordinatewise changes of variables. Thus it is bijective. This gives a biproduct on the twisted inputs.

The biproduct passes through ordinary coinduction and the derived Zuckerman functor in the degree fixed by $Q$. The resulting inclusions have bijective sum, as required. In the enlarged universe `exists_standard_directSum` combines this implication with existence for the whole input and each of its summands. No irreducibility or nonvanishing conclusion is used here.
