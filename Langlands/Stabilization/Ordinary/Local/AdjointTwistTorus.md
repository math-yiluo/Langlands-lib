# A maximal torus in fixed inner twist coordinates

Arthur, *A stable trace formula III*, §7, proof of Lemma 7.2, p. 101,
transfers the maximal torus to the inner form. The criterion
`AdjointTwistTorusStatement` concerns a **fixed** identification.
It applies, for example, when the adjoint cocycle takes values
in the image of the torus in the adjoint quotient.

Let $K$ be an algebraic closure of a field $F$ of characteristic
zero. Let $q:G\to A$ be an adjoint quotient, let $a$ be a Galois
cocycle with values in $A(K)$ and let $e:H_K\to G_K$ realize
`IsAdjointTwist` for $a$. For a maximal torus $i:T\to G$ over $F$,
the following two conditions are equivalent.

* For every $\sigma\in\operatorname{Gal}(K/F)$ the inner action
  of $a_\sigma$ fixes every point of $i(T(K))$.
* There is a unique maximal torus embedding $j:T\to H$ over $F$
  satisfying $e\circ j_K=i_K$ as morphisms of group schemes.

The fixed point condition makes the geometric embedding
$e^{-1}\circ i_K$ Galois equivariant. Smoothness allows one to test
descent on geometric points, and maximality is detected over $K$.
This criterion leaves open the choice of a conjugate identification
and the prescription of local conjugacy classes of embeddings.
