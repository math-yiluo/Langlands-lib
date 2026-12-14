# Trace factorization at one compact open level

This algebraic lemma isolates the trace calculation for a single factor of a product test. The motivating algebra $A$ is a Hecke corner and $V$ is the finite-dimensional space of local fixed vectors. The proof adapts the rank-one calculation of `RestrictedTensor.localOperator_trace` to endomorphisms of a fixed finite-dimensional space.

Let $P:A\to\operatorname{End}(V)$ be a surjective complex algebra homomorphism. `IsKPLevelAction P L` requires a complex linear multiplicative action $L$ by bounded operators on a complex Hilbert space, with $\ker P\subseteq\ker L$. The operator $L(1)$ may be a proper projection. Suppose $T$ is trace class, commutes with the action and satisfies $L(1)T=T$. Then `IsKPLevelAction.trace` gives
\[
 \operatorname{Tr}(L(a)T)=\operatorname{tr}(P(a))\,\frac{\operatorname{Tr}(T)}{\dim V}.
\]
The quotient `kpLevelWeight V T` is zero by convention in dimension zero. In that case the kernel inclusion forces $L=0$ and hence $T=0$.

The functional on the left descends to a linear functional on the full endomorphism algebra by the kernel condition. Cyclicity of the operator trace and the commutation assumption make this functional cyclic. In positive dimension, factor a rank-one map $w\otimes\varphi$ through a chosen basis line using its coordinate functional. Interchanging the two factors gives $\varphi(w)$ times the projection onto that line. A basis expansion now gives proportionality to the ordinary trace on every endomorphism. Evaluating at the identity determines the displayed quotient.
