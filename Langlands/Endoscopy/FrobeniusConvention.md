# Frobenius conventions for Weil representations

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3, Appendix F.1, pp. 202–203, compare the Euler factors of Artin and Deligne. This module treats the Weil group case over a `PadicField` $F$. Let $q$ be its residue cardinality, $I_F$ its inertia subgroup and $V$ the space of the finite-dimensional complex representation $\rho$.

For $\Phi\in W_F$, `frobeniusFactor` uses `spectralReciprocal` to represent the reciprocal of the entire function
\[
 s\longmapsto \det(1-q^{-s}\rho(\Phi)\mid V^{I_F}).
\]
Equality of `ReciprocalEntire` objects compares these entire denominators and makes no choice of a finite value at a pole. The operator on $V^{I_F}$ depends only on the degree of the lift since the quotient of two lifts of the same degree belongs to inertia and acts trivially there.

`deligneL` takes the canonical geometric Frobenius lift and `artinL` takes its inverse. For continuous $\rho$, `frobeniusFactor_dual` proves that replacing $\rho$ by its contragredient has the same effect as inverting $\Phi$. Indeed, `localWeilContinuity` gives finite inertia image. The determinant comparison `eulerPolynomial_invariants_dual_eval` then computes the Euler polynomial of the dual on its inertia invariants by the inverse action on the original invariants. Applying this to both lifts gives
\[
 L_D(s,\rho)=L_A(s,\rho^\vee),\qquad L_A(s,\rho)=L_D(s,\rho^\vee).
\]
Here the subscript $A$ denotes Artin. The comparison concerns Weil representations alone and makes no assertion about monodromy or epsilon factors.
