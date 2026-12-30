# Finite descent and local isomorphisms of adjoint twists

In Arthur, *A stable trace formula III*, §7, proof of Lemma 7.2,
p. 100, the form constructed from the local classes is quasisplit
away from the prescribed places. `AdjointTwistLocalStatement`
gives the implication from local triviality of the adjoint cocycle
to this assertion, together with a finite Galois presentation of
the given inner twist.

Let $F$ be a number field, $q:G\to A$ an adjoint quotient and
$a$ a locally constant Galois cocycle in $A(\bar F)$. Suppose
$e:H_{\bar F}\to G_{\bar F}$ realizes `IsAdjointTwist` for $a$.
Write $\phi_e$ for the induced identification of geometric points.

There is a finite Galois subextension $E/F$ of $\bar F/F$ with a
family $c$ of local isomorphisms from $G$ to $H$ on the cover
$\operatorname{Spec}E$ and a cocycle $\theta$ of $A$ on that cover.
On every relative test scheme, for any two maps $b,d$ to the cover,
$$
c_b\bigl(\operatorname{Int}(\theta(b,d))(g)\bigr)=c_d(g).
$$
Refinement to $\bar F$ and evaluation at the Galois automorphisms
recover $a$ exactly. The map $c$ at the inclusion $E\hookrightarrow
\bar F$ sends $\phi_e(h)$ to $h$.

For any extension $L/F$ and embedding $j:\bar F\hookrightarrow
\bar L$ over $F$, suppose that the restriction along the decomposition
map of $j$ is a coboundary in $A(\bar L)$. Then $G_L$ and $H_L$ are
isomorphic over $L$. In particular, if $G$ is quasisplit then $H_L$
is quasisplit. This applies to completions without any assumption
of simultaneous local triviality.

The finite presentation comes from descent for a finite Galois
cocycle and comparison with the prescribed realization. A local
coboundary trivializes its discrepancy after scalar extension.
