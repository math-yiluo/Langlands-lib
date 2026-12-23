# Local conjugators on a reduced closed geometric orbit

Suppose $G$ is smooth and quasi-compact over a field $F$ and $i:O\hookrightarrow G$ is a reduced closed subscheme. Let $K/F$ be separable algebraic with $K$ algebraically closed. Suppose $O(K)$ maps exactly onto the conjugacy class of $x\in G(K)$. The argument constructs a faithfully flat quasi-compact presentation of $O_K$ and uses it on arbitrary $K$-schemes viewed over $F$.

## Conjugation on the closed subscheme

`exists_flat_projection` works first over an algebraically closed field. The morphism $G\times O\to G$ sending $(g,y)$ to $g i(y)g^{-1}$ lands in the prescribed orbit on rational points. The source is reduced because its projection to the reduced locally Noetherian scheme $O$ is smooth, hence flat with geometrically reduced fibres. The source is also locally of finite type. The rational-point criterion `RadicalFieldExtension.exists_lift_of_rationalPoints` thus gives factorization through the closed immersion. The monomorphism property of the immersion reduces the action laws to the group identities in $G$.

Lift $x$ to a point of $O$. The hypothesis gives transitivity on rational points, so `orbitMapFaithfullyFlat` gives a flat, surjective, quasi-compact map $p:G\to O$. Its composite with the immersion sends $g$ to $gxg^{-1}$.

## Extension of scalars and tests

`geometric_points` compares the rational points of the base change with the $K$-points over $F$. Projection and the pullback universal property transport factorizations through the immersion in both directions. The group equivalence transports the conjugacy condition. In `exists_geometric_projection`, separability gives reducedness after base change by `SeparableReducedBaseChange.isReduced_pullback`, while smoothness, quasi-compactness and the closed immersion are preserved by base change. Applying the preceding argument yields $p:G_K\to O_K$.

`projection_on_tests` uses the adjunction for composition and pullback to read $i_Kp$ on each test $Z$ over $K$ as the conjugation formula in $G(Z)$ over $F$. Given a morphism $u:W\to\operatorname{Spec}K$ over $F$ and $y:W\to O$, `exists_local_conjugator` pulls $p$ back along the lift of $y$ to $O_K$. The first projection gives a faithfully flat quasi-compact $f:Z\to W$. The second supplies $k\in G(Z)$ with

$$
 i\circ y\circ f = k (x\circ u\circ f) k^{-1}.
$$

Conversely, `factors_of_conjugate` lifts a given conjugator on $W$ to a point of $G_K$, applies $p$ and uses the adjunction to obtain a factorization through $i$ on $W$ itself. This direction requires no further cover.
