# Compact moments through a closed graph

This is a consequence of admissibility and the smooth induction model, used to transfer integrals along a refinement. For a `PrincipalGraph` between two Hilbert representations, let $(x,y)$ belong to the graph with $y$ smooth. Fix Haar probability on a compact subgroup $K$ for which the first representation is admissible, a left-finite weight $t$ on $K$ and a continuous functional $D$ on smooth vectors of the second representation. `bounded` constructs a bounded linear functional $L$ on the first Hilbert space such that

$$
L(x)=\int_K t(k) D(\tau(k)y)\,dk.
$$

Both coordinates can be averaged together because the graph is invariant, linear and closed. The second average is the underlying vector of a weak integral in the smooth topology, as in `ArchimedeanMoments`. The first average has finite-dimensional range by admissibility. Compose the algebraic extension of the graph map on that range with an algebraic extension of $D$ to obtain a continuous functional there. On the averages in question both extensions act on their original domains. Composing with the first averaging operator gives $L$.

For the principal series on the smaller Levi, `moment` chooses this functional with $D$ equal to evaluation at one followed by a continuous scalar test. For a unitary smaller inducing coefficient, `moment_apply` applies smooth Hilbert reconstruction to the level section at $g$. Evaluation after the compact action then reads the refined section at $g k^{-1}$. The same functional works for every section pair related by the graph, every $g$ and every outer exponent.
