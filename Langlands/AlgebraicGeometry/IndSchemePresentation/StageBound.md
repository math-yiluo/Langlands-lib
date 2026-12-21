# A sequence criterion for a uniform stage bound

Let $P$ present $F$ by a sequence of finite type schemes with closed
transition maps over a field $K$. Write $R=\prod_{i\in\mathbb N} K$.
The map `sequenceEval K i` is the $i$-th projection $R\to K$.
A subset $T$ of $F(K)$ satisfies `Interpolates F T` if for every sequence
$x_i$ of its points there are a strictly increasing $\varphi:\mathbb N\to
\mathbb N$ and $p\in F(R)$ with $p_i=x_{\varphi(i)}$ for all $i$, where
$p_i$ denotes evaluation by the $i$-th projection.

`StageBoundStatement` asserts that this condition is equivalent to
containment of $T$ in the image of a single stage. It also asserts that a
set bounded in this way is finite if it meets each connected component
of $F(K)$ in at most one point, using the final topology from the stages.

This criterion is derived from affine covers of the stages and their
Noetherian topology. It is designed to study the finiteness of lattice
translates meeting a fixed truncation in Ngô, *Le lemme fondamental pour
les algèbres de Lie*, §3.4. A point over the product ring determines a
sequence of field points. The condition only asks for such a lift on a
subsequence, since that is enough to rule out sequences escaping every stage.
