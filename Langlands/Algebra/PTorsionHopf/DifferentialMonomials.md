# Reduced monomials over differential constants

Let $A$ be a commutative algebra over a field $k$ of characteristic $p$. For a finite family of $k$-derivations $D_i$ of $A$, `differentialConstants` is the subalgebra they annihilate. It contains every $p$-th power by the Leibniz rule.

Suppose $b_j$ are elements of $A$ with $D_i b_j=\delta_{ij}$. Then `linearIndependent_reducedMonomial_of_derivations` proves that the reduced monomials of `PrimitiveMonomials` are linearly independent over any subalgebra of these constants. This is a differential criterion for independence, derived directly from the Leibniz rule and `CharP.natCast_injOn_Iio`.

Indeed, the operator $b_iD_i$ multiplies a term $c_\gamma b^\gamma$ with constant coefficient by $\gamma_i$. Fix a term indexed by $\delta$ in a vanishing sum. To remove another index $\gamma$, choose $i$ where the exponents differ and apply $b_iD_i-\gamma_i$. This kills the other term and rescales the chosen term by a nonzero field element. Induction on the remaining finite set proves that each term vanishes. Repeated differentiation then removes each power of $b_i$, since all positive exponents below $p$ are invertible in $k$. The argument works even when $A$ has zero divisors.
