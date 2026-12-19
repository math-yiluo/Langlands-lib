# Proof for a finite singleton at a fixed datum

`Langlands.Endoscopy.Generic.smoothConjecture_of_principal` proves
`SingletonApplicationStatement` by applying `singleton` to a paired packet
with label map the identity on `Q.I` and characters $η_i$.

If surjectivity is only given for the full packet, `singletonRestriction`
compares any full character with the trivial one. Both occur, and the
restricted labels coincide since `Q.I` is a singleton. Thus every full
character takes value one on $q(b)$. Separation by complex characters
of the finite abelian quotient gives $q(b)=0$, and injectivity gives
$b=0$. Every character of $B$ therefore agrees with the sole $η_i$.

For `connectedSum`, evaluate the defining weighted distribution at the
identity sign. The Arthur sign vanishes and all weights are one. Group
the sum by the fibers of `res` and apply `RestrictsAt`. The index is
one or two, so it cancels its inverse. Evaluating the sum of the $T_i$
pointwise now gives the connected realization required by `singleton`.

For each $i$ use the singleton cardinality to take $i$ as the unique
index. Apply `Tempered.regularLimit` to the ordinary expansion with all
weights one. Both the weighted distribution and the sum inside each
regular coefficient reduce to their terms at $i$. Composition with the
Fourier map gives exactly the regular distributions of $A_0$.

The other analytic inputs pass directly to `singleton`. The generic
member and uniqueness are unchanged, since the labels are the indices
of `Q` itself. To obtain triviality of the component trace at any $s$,
write it as $e_0(b)$ and use the trace identity and $η_i(b)=1$.
