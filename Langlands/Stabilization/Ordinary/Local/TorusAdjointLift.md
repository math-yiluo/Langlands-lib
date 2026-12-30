# Recovering the torus cocycle of a matched inner twist

This is a local input to the version of Arthur, *A stable trace formula
III*, §7, proof of Lemma 7.2, pp. 100–101, that uses classes in the
adjoint image of a maximal torus. It concerns the choice of a cocycle
once the geometric identification matches two rational embeddings.

Let $F$ have characteristic zero and $K$ be an algebraic closure. Let
$q:G\to A$ be an adjoint quotient, $i:T\to G$ a maximal torus, and
$d:D\to A$ a closed commutative subgroup through which $qi$ factors by
$p:T\to D$. The principal example is the image torus in
`TorusAdjointTransferStatement`. No surjectivity of $p$ is needed here.

`TorusAdjointLiftStatement` has two conclusions.

1. If $t\in A(K)$ acts trivially on every point of $i(T(K))$, there is
   exactly one $y\in D(K)$ mapping to $t$. Indeed a lift of $t$ to
   $G(K)$ centralizes $i(T(K))$, and a maximal torus in a connected
   reductive group is its own centralizer.
2. Let a locally constant cocycle $a$ of $\mathrm{Gal}(K/F)$ with values
   in $A(K)$ describe the Galois action on $H$ in coordinates
   $e:H_K\to G_K$ as in `IsAdjointTwist`. Suppose $j:T\to H$ is a
   maximal torus with $e j_K=i_K$. There is exactly one locally constant
   cocycle $z$ in $D(K)$ with $d(z_\sigma)=a_\sigma$ for all $\sigma$.
   The action on the matched torus forces the pointwise condition in
   part 1. Injectivity of $d$ on points then recovers the cocycle law.

Both assertions concern fixed coordinates. Conjugating an arbitrary
identification to match rational embeddings is a separate question.
