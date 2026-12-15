# Commuting actions on a multiplicity space

`TwistedOccurrence π X Y` specifies a topologically irreducible unitary
representation $\sigma$ occurring in $\pi$ by a nonzero bounded intertwiner.
A surjective map of the group twists $\sigma$ and $\pi$ through a unitary $U$
and a bounded operator $Y$ respectively. There is a trace-class operator $A$
with nonzero trace such that $XTU=TA$ for every bounded intertwiner $T$.

## Origin and proof

These data isolate what is needed of a local test operator in a product.
Let $J$ be the evaluation map of an `IsotypicProduct` for a different
action. Suppose $\pi$ and $X$ commute with that action, $\pi$ is unitary,
and $YJ(x,r)=J(U_0 x,Br)$ for some unitary $U_0$. By `compress_apply`,
$\pi$ induces an action on the multiplicity space, and the inner product
formula for $J$ gives its unitarity. Commutation passes to compression
by injectivity of evaluation at the unit vector.

`IsotypicProduct.occurrence` gives a twisted occurrence for the induced
action, the compression of $X$ and the operator $B$. Indeed, the adjoints
of $J(x,\cdot)$ intertwine the actions by `adjoint_mem_boundedIntertwiners`.
Composing a nonzero intertwiner with these adjoints gives at least one
nonzero composite since the pure tensors span densely. The twist identity
follows by evaluating at the inverse image of the chosen unit vector under
$U_0$. Composing any intertwiner into the multiplicity space with evaluation
at the unit vector yields the test identity with the same $U$ and $A$.
