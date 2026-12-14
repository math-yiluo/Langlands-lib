# From a central separator to a trace-one element

`CentralSeparator O σ` records a central element $a$ of an algebra lying in the subalgebra $O$ whose difference $w=a-\sigma(a)$ from its conjugate is an integral unit, meaning $w,w^{-1}\in O$. This is the condition provided by unramified matrix charts in `exists_scalar_sub_involution_unit`.

`CentralSeparator.traceOne` constructs `CentralTraceOne O σ` when $O$ is finite over a local base ring $R$. Both $w$ and its inverse are central and skew under the involution. If $2$ is a unit take $t=(1+w)/2$, with conjugate difference $w$. Otherwise take $t=aw^{-1}$, whose trace is one and whose conjugate difference is $2t-1$. Left multiplication by $2t-1$ reduces to minus the identity modulo the maximal ideal of $R$, so its image is all of $O$ by Nakayama's lemma. The resulting right inverse is a two-sided inverse by centrality.
