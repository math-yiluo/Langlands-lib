# Truncation of an action groupoid by the degree kernel

The following action-groupoid argument isolates the effect of an integral height on a quotient. In a truncation problem the height records a lattice translate and the test selects those translates meeting the prescribed truncation condition.

Let $P$ act on $M$, let $K$ act on $N$, and let $\Lambda$ be an abelian group written additively. A `DegreeFibre.Restriction` consists of the following properties of the given maps.

* The homomorphism $\iota\colon K\to P$ is injective with image the kernel of a surjective degree map $d\colon P\to\Lambda$.
* The map $j\colon N\to M$ is injective and equivariant for $\iota$.
* The height $t\colon M\to\Lambda$ satisfies $t(p x)=t(x)+d(p)$.

Suppose an equivalence $e$ identifies the action groupoid $[P\backslash M]$ with $\operatorname{Discrete}(I)\times D$. Write $i(m)$ for the discrete label and suppose membership in $j(N)$ is equivalent to a predicate $R(i(m),t(m))$. Then `Restriction.equivalence` gives
\[
 [K\backslash N]\simeq
 \operatorname{Discrete}\{(i,l)\in I\times\Lambda:R(i,l)\}\times D.
\]
The new label is exactly $(i(j(y)),t(j(y)))$.

The functor extends the arrows, applies $e$, keeps the residual coordinate in $D$ and records the height. Arrows preserve the extra coordinate because they have degree zero. Faithfulness follows from faithfulness of $e$ and injectivity of $\iota$. For fullness, an arrow between the images has equal discrete labels and equal heights at its ends. Lift the residual arrow with the unique discrete arrow by fullness of $e$. The height formula forces its label in $P$ to have degree zero, so it lifts to $K$, and injectivity of $j$ verifies the endpoints. For essential surjectivity, start with the inverse image under $e$ of the old label and residual object. Act by a group element whose degree is the difference between the desired and current heights. This preserves the old label and the residual isomorphism class. The test now ensures a preimage in $N$.

## Twisted actions

Suppose the two actions have compatible automorphisms on the groups and sets, and $\iota,j$ intertwine them. Write $\sigma,\tau$ for the automorphisms on $P,M$. The object map `extend` sends a twisted point $(y,g)$ to $(j(y),\iota(g))$. It is injective and equivariant for twisted conjugation on the labels. With height taken on the underlying point, `twisted` gives a restriction of the same kind.

If $t(\tau x)=t(x)$ then the equation $p\tau(x)=x$ forces $d(p)=0$. Hence the pair lifts exactly when $x$ lies in $j(N)$, by `mem_extend`. For a decomposition of the full twisted groupoid, it therefore suffices to check $R$ on the underlying points of its twisted objects, using their full twisted labels. Applying the preceding equivalence proves `twisted_equivalence` with the same residual category and the indicated label and height formula. No finiteness of the degree group or of the original groupoid is needed.
