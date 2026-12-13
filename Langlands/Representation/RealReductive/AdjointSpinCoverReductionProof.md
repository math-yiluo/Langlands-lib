# Restricting an adjoint lift to a connected covering group

`adjointSpinCoverReduction` proves `AdjointSpinCoverReductionStatement`.
The argument combines the open mapping theorem for locally compact groups
with the identity component realization of `CompactCartan`. It uses the
finite kernel twice, for local invertibility and for the universe bound.

## Topology of the projection

Assume $G$ is connected. The real reductive group $H$ is locally compact
and second countable, hence $\sigma$-compact. Since $G$ is locally compact
and Hausdorff, the open mapping theorem makes the continuous surjection
$p$ open. It is therefore a quotient map. Its kernel is discrete by
finiteness and the Hausdorff property of $H$, so the quotient covering
map theorem for homomorphisms gives a local homeomorphism. The identity
component $U$ is open in $H$. Its image is an open subgroup of $G$, hence
also closed. This subgroup contains the identity, so it equals $G$.

## Size and realization

Choose a section $a$ of $p$ as a map of sets. The assignment
$$x\longmapsto (p(x),a(p(x))^{-1}x)$$
is an injection into $G\times\ker p$. Numbering the finite kernel gives
a target in universe $v$. Thus both $H$ and $U$ are small in that universe.
Use `Shrink` to obtain a group $L$ in universe $v$ with an isomorphism
$e:L\to U$ that is also a homeomorphism. In particular $L$ is connected.
Pull back the real reductive realization of $U$ along $e$. Its embedding
into the units of $B$ has exactly the same range, so openness in the hull
and stability under the dagger are preserved.

## Restriction

Write $i:L\to H$ for $e$ followed by inclusion. This is an open embedding,
so $p\circ i$ is still a local homeomorphism. It is surjective by the
image calculation, with finite central kernel by injectivity of $i$.
Membership in the prescribed maximal compact subgroup is tested by the
unitarity of the image in $B$. This gives the required preimage equality
because the embedding into $B^\times$ is the original embedding composed
with $i$. Finally $j\circ i$ is continuous and satisfies each Clifford
identity by evaluation at $i(x)$.
