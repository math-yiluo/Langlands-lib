# Conjugacy on split maximal tori

The split Bruhat decomposition places a point over a local ring in a left translate of the opposite cell.
The theorem `cell_intertwining` uses this fact to compare toral points in
an argument for Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§1.1, Theorem 1.1.1. Given $g$ over a local algebra $A$, it supplies one
rational normalizer element $n$ such that on every scheme over
$\operatorname{Spec} A$, the equation
$$
(n^{-1}g)x=y(n^{-1}g)
$$
for torus points $x,y$ implies $x=y$. In this equation all points are
viewed in the ambient group and the coefficients are pulled back to the
test scheme. Allowing arbitrary tests includes the dual numbers needed to
compare toral Lie vectors.

Choose a Borel containing the split maximal torus by using a generic
cocharacter. Apply `splitBruhatDecomposition` to this pair. For the regular
cocharacter supplied by the decomposition, let $U^-$ be the opposite
unipotent group and $B$ the parabolic representing the Borel. Each Bruhat
stratum factors through a left translate $n(U^-B)$, since the first factor
of its cell map lies in $U^-$. The translated multiplication map is an
open immersion. Choose the translate containing the image of the closed
point. Its inverse image contains the entire local spectrum since every
point specializes to the closed point. Lifting through this open immersion
gives $g=nvb$ with $v$ in $U^-$ and $b$ in $B$.

Pull this factorization back to the test scheme. The equation becomes
$vb x=yvb$, giving
$$
v^{-1}(yvy^{-1})=bxb^{-1}y^{-1}.
$$
Torus points centralize the cocharacter and its opposite, so the left side
lies in $U^-$ and the right side in $B$. Their intersection is trivial by
`Dynamic.eq_one_of_mem_opposite_unipotent_of_mem_parabolic`, giving
$bx=yb$. Take the limit under the cocharacter. Uniqueness and
multiplicativity give $zx=yz$ for the limit $z$ of $b$. This limit belongs
to the centralizer of the regular cocharacter, which is exactly the torus
by `centralizer_comp_eq_range_of_isRegular`. Commutativity and cancellation
in the torus give the conclusion.
