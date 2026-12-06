# Integrating exponential twists in the compact picture

Use the compact picture with a Hausdorff topological group \(G=PK\), a closed subgroup \(P\), a compact subgroup \(K\), and a jointly continuous inducing action on a complex Banach space \(V\). Let \(s\) be the relative parameter on \(G\) arising from a continuous homomorphism \(P\to\mathbb R^d\) that vanishes on \(P\cap K\). Write \(A_z(g)\) for the action at \(z\in\mathbb C^d\) in the common compact section space.

On \(G\) take the Borel measurable structure with measurable multiplication and a left-invariant measure \(\mu\) finite on compact subsets. For a continuous compactly supported \(f\colon G\to\mathbb C\), `coinducedExponentialTwistOperator` integrates the \(f\)-weighted action as a linear operator on the compact section space. The integral is first taken in \(C(K,V)\). Continuous evaluation commutes with the integral, so the covariance of every translated section gives the covariance of the integral.

For a fixed section \(w\), the integrated value at \(k\) is
\[
(T_z w)(k)=
\int_G \exp\!\left(\textstyle\sum_i z_i s_i(g)\right)
 f(k^{-1}g)\,(A_0(g)w)(1)\,d\mu(g).
\]
The proof uses the change of variables by left multiplication, followed by the pointwise exponential-twist identity at the identity of \(K\). The amplitude \(g\mapsto[k\mapsto f(k^{-1}g)(A_0(g)w)(1)]\) is continuous into \(C(K,V)\) and vanishes outside \(K\operatorname{tsupp}f\), which is compact. This yields `coinducedExponentialTwistOperator_eq_exponentialIntegral`. Applying `differentiable_exponentialIntegral` to this amplitude proves `differentiable_coinducedExponentialTwistOperator` in the supremum norm on \(C(K,V)\).
