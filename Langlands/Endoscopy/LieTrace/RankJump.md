# Adjoint rank along a transverse slice

Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques*
(1995), IV.3–IV.4, pp. 55–58, uses the weights of a triple at a nilpotent
direction to study support at infinity. `RankJumpStatement` is a derived
slice lemma for an induction on the dimension of the adjoint kernel.
It adapts the displacement argument of `Langlands.Algebra.NilpotentRankSlice`
to the local field setting.

Let $F$ be a field with a $T_1$ topology making it a topological ring,
and $L$ a finite-dimensional Lie algebra over $F$ with its module topology.
Take an $\mathfrak{sl}_2$ triple $(h,z,f)$ and a linear complement $W$ of
$\operatorname{im}(\operatorname{ad}z)$ stable under $\operatorname{ad}h$.
Assume that $[h,w]=2w$ in $W$ implies $w=0$. In some neighborhood of zero
in $L$, every nonzero $w\in W$ such that $z+w$ is the raising element of
another triple satisfies

$$
\operatorname{rank}(\operatorname{ad} z)
<\operatorname{rank}(\operatorname{ad}(z+w)).
$$

Indeed, the new image and $W$ still span $L$ by openness of a determinant
condition. With $h'$ from the second triple, the vector
$2w-[h,w]=[z+w,h-h']$ witnesses a nonzero intersection. This argument
requires neither integration of the triple nor a characteristic restriction.
