# Matching the prescribed torus class at a finite place

`TorusAdjointAtPlaceStatement` gives a criterion for the local comparison
in Arthur, *A stable trace formula III*, §7, proof of Lemma 7.2, pp. 100–101.
It applies once the global form and its torus have been constructed and
both geometric charts identify the given embeddings. It treats a single
finite place, with the two groups and embeddings over the same completion.
It does not assert the existence of global data or compare Levi subgroups.

Let $F$ be a number field and $q:G\to A$ an adjoint quotient. Fix maximal
tori $i:T\to G$, $d:D\to A$ and a surjection $p:T\to D$ with $dp=qi$.
Let $H$ be a connected reductive form with geometric chart $e$ realizing
an adjoint twist by $a$, and let $j:T\to H$ satisfy $ej=i$ geometrically.
At a finite place $v$, put $L=F_v$ and $K=\overline L$. Assume
`IsTorusComponent F d a v x`. Thus for the standard lift of $v$, the
localized cocycle is the image under $d$ of a locally constant torus
cocycle of class $x\in H^1(L,D)$. This is the component condition in
`RealizesTorusTransfer`.

The quotient $q_L$ is adjoint. Consider any local twist $J$ of $G_L$ by
a locally constant adjoint cocycle $b$ with chart $l:J_K\to G_K$ and
maximal torus $k:T_L\to J$ such that $lk=i_L$ geometrically. The following
conditions are equivalent.

1. There is a locally constant cocycle $w$ with values in $D_L(K)$ whose
   class is `LocalTorusComparison.classEquiv F L D x` and whose image by
   $d_L$ equals $b$ pointwise.
2. There are an $L$-isomorphism $f:H_L\to J$ and a point $t\in A_L(K)$
   such that $fj_L=k$ over $L$ and, for all $y\in H_L(K)$,
   $$l(f(y))=\operatorname{Int}(t)e_v(y).$$
   Here $e_v$ is `completionChart` for the standard lift of $v$.

The equivalence uses `AdjointTwistCompletionStatement` for the chart and
`TorusAdjointMatchingStatement` for the two forms over $L$. In the reverse
direction the matched embedding of $T_L$ lets one recover the torus
cocycle lifting $b$ by `TorusAdjointLiftStatement`. The same class thus
controls the isomorphism of the forms together with their given embeddings.
