# Comparing geometric image classes

The point correspondence of Langlands and Shelstad, *On the definition
of transfer factors* (1987), §1.3, pp. 6–7, sends an endoscopic geometric
conjugacy class to a single geometric conjugacy class in the ambient group.
`conjugate_image` proves the case needed for [unique_lift](WeilZComparison.md).
Given an admissible choice with strongly regular ambient point and another
admissible embedding at the same endoscopic point, it produces a conjugator
in the quasi-split group over the separable closure $K$.

Write $f:U\to T$ and $f':V\to S$ for the embeddings after base change to
$K$. The argument adapts the comparison of tori in
[AdmissibleEmbeddingTransport](AdmissibleEmbeddingTransport.md). Here the
ambient conjugator must be constructed.

1. `Weil.endoscopicCentralizerLeTorus` bounds the centralizer of the
   endoscopic point by the first endoscopic torus. Thus
   `exists_torusHIso_of_centralizer` identifies $U$ with $V$ by an
   isomorphism $\psi$ preserving the inclusions in $H$ and the chosen point.
2. Comparing the two sets of conjugators from the pinned tori gives
   isomorphisms $e_H:U\to V$ and $e:T\to S$. The two embeddings induce
   the same map $\ell$ on the pinned cocharacter lattices. Cocharacters
   determine maps from a split torus, so $f'\circ e_H=e\circ f$.
3. In `weyl_image`, the automorphism $e_H^{-1}\circ\psi$ is induced by a
   normalizing point of $U$. The coroot correspondence of the first choice
   and `exists_normalizingPoint_comp_eq_of_coroots` give a normalizing point
   of $T$ inducing $\theta$ with $f\circ e_H^{-1}\circ\psi=\theta\circ f$.
   Consequently $f'\circ\psi=e\circ\theta\circ f$. The product of the
   conjugator for $e$ and the normalizing point for $\theta$ induces the
   desired conjugation on the image maps.

Evaluating at the given point and using `basePoints` to return to
$G(K)$ proves geometric conjugacy of the two images.
