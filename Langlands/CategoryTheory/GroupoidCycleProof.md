# Cyclic descent for weighted fixed groupoids

`Langlands.GroupoidCardinality.cycle` proves [the cycle statement](GroupoidCycle.md).
The equivalence evaluates a tuple at zero. An explicit inverse shows why the
edge functors can be arbitrary, and a product calculation in $K^\times$
accounts for every structure arrow exactly once.

## Evaluation and its inverse

Write $P_i$ for the path from $0$ to $i$ and $L=T P_d$ for the return
functor. For a fixed tuple $x$ with structure arrows $u_i$, the partial
arrows $p_i^x\colon P_i(x_0)\to x_i$ start with the identity and satisfy
$p_{i+1}^x=u_{i+1}\circ F_i(p_i^x)$. For a morphism $f\colon x\to y$,
`Cycle.partialArrow_naturality` proves

$$
f_i\circ p_i^x=p_i^y\circ P_i(f_0).
$$

At each step the proof applies $F_i$ to the preceding square and composes
it with the square for $f$ at $i+1$. The same argument with $T$ and the
square at zero gives `Cycle.round_naturality`. Thus `Cycle.toLoop` sends
$x$ to $(x_0,u_0\circ T(p_d^x))$ and $f$ to $f_0$. The natural comparison
with projection to zero is the identity, so its compatibility with
`Cycle.round` follows from the identity laws.

`Cycle.fromLoop` sends a return object $(a,r)$ to the tuple $P_i(a)$,
with structure $r$ at zero and identities at the other coordinates. Its
map on an arrow $g$ has components $P_i(g)$. The square at zero is the
return morphism condition on $g$.

Applying `toLoop` and then `fromLoop` gives a tuple isomorphic to $x$ by
the family $p_i^x$. These arrows are invertible in the factors. Their
recursion gives the successor squares, and the definition of `round` gives
the square at zero. The displayed naturality equation makes this a natural
isomorphism. In the other order, induction shows that all partial arrows
of the constructed tuple are identities, so the identity on $a$ gives a
natural isomorphism back to $(a,r)$. `Cycle.equivalence` combines the two
isomorphisms with `CategoryTheory.Equivalence.mk`.

## Weights and mass

`Cycle.map_path` iterates the compatibility of the arrow weights along the
first $i$ edges. Including the last edge gives $w_0(Lg)=w_0(g)$. For a
return morphism $g\colon(a,r)\to(a',r')$, applying $w_0$ to its square
therefore gives

$$
w_0(r')\,w_0(g)=w_0(g)\,w_0(r).
$$

Commutativity and cancellation in $K^\times$ make the value of $w_0(r)$
in $K$ invariant. This defines `Cycle.returnWeight`.

For a fixed tuple put $s_i=w_i(u_i)$ and $b_i=w_i(p_i^x)$. Functoriality
and edge compatibility give $b_0=1$ and $b_{i+1}=s_{i+1}b_i$. Splitting
the product of the $b_i$ at its last and first terms gives

$$
\left(\prod_{i<d} b_i\right)b_d
=\prod_{i<d}b_{i+1}
=\left(\prod_{i<d}s_{i+1}\right)\left(\prod_{i<d}b_i\right).
$$

Cancelling the common product and including the last edge yields
$w_0(u_0\circ T(p_d^x))=s_0 b_d=\prod_{i=0}^d s_i$ in `Cycle.map_round`.
Taking values of units gives the product in $K$. For $d=0$ both products
over $i<d$ are empty and the weight is just $s_0$.

Finally, given finiteness of the return fixed groupoid,
[`IsFinite.of_equivalence` and `weightedCard_pullback`](GroupoidCardinality/Basic.md)
transfer finiteness to the shift fixed groupoid and identify the weighted
sums. The equivalence preserves both the isomorphism classes and the
automorphism orders used in those sums.
