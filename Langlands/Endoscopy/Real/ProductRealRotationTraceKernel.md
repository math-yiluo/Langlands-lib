# Cancellation of the reflection operators

Let $\sigma$ be the continuous automorphism by which $-1$ acts. For a unitary lift of $\pi$ write $J$ for its operator at the negative component generator. The semidirect product law gives $J^2=1$ and $J\pi(g)=\pi(\sigma(g))J$. Moving $J$ through the vectorwise Bochner integral gives $J\pi(f)=(\pi\circ\sigma)(f)J$ on tests of the norm-one slice.

`negativeOperator` is $A_f=\pi(f)J$. For an oriented class it is trace class with trace `orientedTrace` at $-1$. In the product of two such operators, `cancel_components` gives

$$
\pi(g^{-1})A_k\pi(g)A_f
=\pi(g^{-1})\pi(k)\pi(\sigma(g))(\pi\circ\sigma)(f).
$$

`traceKernel` is the operator trace of the right side and thus requires only the original action and the automorphism. The proof leaves both test functions and the measure fixed, so no change of variables by the automorphism is needed.
