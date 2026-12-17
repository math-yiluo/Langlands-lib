# Effective descent of framed classes represented by loops

`Langlands.GroupScheme.Loop.LoopClassDescentStatement` states a descent
property of the framed Grassmannian. Let $K$ be a field and $G$ a smooth
affine group scheme over $\operatorname{Spec} K[[t]]$. Let
$\iota\colon A\to B$ be a faithfully flat map of Noetherian commutative
$K$-algebras. For $g\in G(B((t)))$, write $y$ for the isomorphism class
of `ofLoop G g`, the regular left torsor on the disc with punctured
section $g$.

Suppose that for every commutative $K$-algebra $C$ and every pair
$a,b\colon B\to C$ agreeing on $A$, the two images of $y$ in
$\operatorname{Gr}_G(C)$ agree. Then there exists
$x\in\operatorname{Gr}_G(A)$ with image $y$ under `mapGrassmannian G ι`.
The rings may have nilpotents, and $C$ need not be Noetherian.

This is an internal form of the existence part of the sheaf condition
for `grassmannian G`, restricted to classes in the image of `ofLoop`
over $B$. The overlap condition can equivalently be tested on the two
inclusions into $B\otimes_A B$ by the tensor product universal property
and functoriality. By `ofLoop_map_rel` and `ofLoop_rel_iff` it asks that
$a(g)^{-1}b(g)$ come from a positive loop. Thus the two loops may differ
by an integral change of trivialization. The conclusion allows an arbitrary
disc torsor with a punctured section over $A$. It requires neither a loop
representative over $A$ nor a uniqueness assertion. This module states
the descent property without proving it.
