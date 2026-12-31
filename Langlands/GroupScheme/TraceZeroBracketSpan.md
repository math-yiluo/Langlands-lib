# Brackets in trace-zero factors over a finite extension

The lemmas in `Langlands.GroupScheme.KottwitzHilbert` verify the bracket-span hypotheses of `KottwitzKillingAssemblyStatement` for commutator-preserving maps out of the trace-zero spaces in `KottwitzKillingDivisionStatement`. Their purpose is to use the Killing form over the base field even when the factor is defined over an extension.

Let $E/K$ be a finite extension of fields of characteristic zero and $B$ a finite-dimensional central simple $E$-algebra. Take an $E$-linear functional $T$ on $B$ satisfying $T(bc)=T(cb)$ and $T(1)\ne 0$. Suppose $i$ is a $K$-linear map from $\ker T$ to a Lie algebra over $K$ carrying commutators to brackets. Then `mem_bracket_span_of_cyclic` places each $i(x)$ in the **$K$-span** of the brackets $[i(u),i(w)]$.

The proof projects onto the trace kernel by
$$
P(b)=b-\frac{T(b)}{T(1)}1.
$$
Cyclicity makes $P$ act as the identity on commutators. Centrality of the corrections gives $P(bc-cb)=P(b)P(c)-P(c)P(b)$.

Test against any $K$-linear functional $\varphi$ annihilating the bracket span. The functional $g=\varphi\circ i\circ P$ on $B$ is cyclic by the projection identity, and it vanishes on scalar elements. By `Langlands.CentralSimple.eq_trace_mul_reducedTrace` it has the form $\operatorname{Tr}_{E/K}(d\operatorname{Trd}(\cdot))$. In `traceFunctionalConstant` the coefficient $d$ is obtained linearly from the restriction of $g$ to scalars, so it is zero. As $P$ fixes $\ker T$, this proves $\varphi(i(x))=0$. The annihilator criterion for membership in a subspace finishes the proof.

`mem_bracket_span_trace` uses the ordinary trace on endomorphisms of a positive-dimensional finite-dimensional $E$-space. The matrix algebra equivalence transports simplicity via the order isomorphism of two-sided ideals. `mem_bracket_span_reducedTrace` uses reduced trace on a central division algebra, checking its cyclicity and its value on the identity by applying a splitting chart and computing matrix traces. In the two cases $T(1)$ is respectively the dimension and the reduced degree, both nonzero in $E$.
