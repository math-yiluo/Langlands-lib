# Restricting regular operators along a subgroup

`ArthurSubgroupStatement` is an internal comparison for the permutation
step of the co-tempered scalar relation. It combines the regular tensor
comparison of `ArthurTensor` with smooth restriction of sections. The two
groups and their inducing spaces may have different universes.

Let $A$ and $B$ realize operators $a$ and $b$ on $U$ and $U'$ for $G$ and
$H$. Assume `ArthurAction.SubgroupData` along a continuous homomorphism
$j\colon H\to G$ with an identification $e\colon W\otimes B.V\simeq A.V$.
The compact groups, parabolics, height directions, Weyl representatives
up to correction, radicals, quotient maps and normalized lines must match
as specified there. The Levi actions and extensions must respect $e$.
A smooth character $\delta$ relates the normalized parabolic actions and
is trivial on the inverse Weyl representative times each radical element.

There is an injective linear map $v\colon U\to (G\to W\otimes U')$ with
$$
 A(f)(j(y)x)=\delta(y)e\big((1\otimes\operatorname{ev}^B_y)v(f)(x)\big),
$$
where $A(f)$ denotes the section in the coordinates of $A$. For $k$ in
the compact subgroup of $A$, one has $v(af)(k)=(1\otimes b)v(f)(k)$.
If $b$ is the identity, then $a$ is the identity on all sections. This
last conclusion uses the Iwasawa decomposition for $G$.
