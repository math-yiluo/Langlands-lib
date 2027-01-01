# The sign cocycle at infinity

Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations*, §3.7 and the proof of Proposition 4.4.1 use local Tate–Nakayama theory in the rigid pairing. This calculation compares its explicit cup cochain at infinity to the representative in `TransferFactor.Global.HasInfiniteTorusValue`.

At an infinite place $v$, `level v` uses the trivial open subgroup of the absolute Galois group and integer parameter one. On its Galois quotient `sign v` takes the value $-1$ when both arguments are nonidentity and $1$ otherwise. `fundamental` verifies the local invariant. In the complex case the group is trivial and the prescribed invariant is zero. In the real case the quotient has order two. The sign cocycle has order-two value $-1$, so the norm criterion rules out a coboundary, giving invariant $1/2$.

For every cocharacter $x$ of a commutative group scheme over the completion, `cup_apply` computes the resulting Tate cochain. At the identity all terms are one. For a nonidentity $\sigma$ only the term indexed by its class in the quotient can contribute. The quotient by the trivial subgroup has a unique representative, so the action on $x$ is that of $\sigma^2=1$. This leaves $x(-1)$ in the classical point convention. The cochain computation does not require a norm condition on $x$.
