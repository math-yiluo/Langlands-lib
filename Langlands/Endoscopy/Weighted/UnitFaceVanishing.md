# Vanishing for a unit discriminant outside a proper face Levi

Let $M\subseteq L\subsetneq G$, with $L$ the centralizer of a model direction $\nu$ and $M$ the original Levi of the local family. Assume `FaceUnitRatio`, so the ratio of the normalized Lie discriminant factors for $L$ and $G$ is at most one in every rational class. Under the integral model, Levi direction and invariant frame hypotheses, `LocalLieFamily.value_zero_of_face_unit` proves vanishing of the local weighted value for arbitrary class coefficients.

## Restricting chambers to the Levi

For $g\in L(F)$ and an arbitrary chamber with parabolic $P$ and radical $U_P$, `LocalLevi.chart_factor_mem_face` obtains
$$
g=mnk,\qquad m\in M(F),\quad n\in (L\cap U_P)(F),\quad k\in K,
$$
where $K$ is the integral subgroup. To see this, refine $\nu$ by the chamber cocharacter. They commute and the intersection of their centralizers is $M$. The commuting refinement has parabolic $(L\cap P)U_\nu$. Its Iwasawa decomposition gives $g=lt k_0$ with $l\in (L\cap P)(F)$ and $t\in U_\nu(F)$. Then $g^{-1}l\in L(F)$ and $(g^{-1}l)t\in K$, so integrality of the Levi factor gives $g^{-1}l\in K$. Decompose $l$ in $P$ to obtain the assertion.

There is a refinement of $\nu$ whose chamber height vanishes on $(L\cap U_P)(F)$, by `exists_refining_height`. Thus the given chamber and this refinement have the same height at $g$, since both see only the translation by $m$. This proves `height_eq_refinement` without a refinement hypothesis on $P$.

## The missing dimension

In each contributing coset, `face_factor_of_unit` allows the representative to be written $gk$ with $g\in L(F)$. Integral right translation preserves every height. By the preceding restriction and `Coordinates.project_height`, all chamber heights have the same projection onto the fixed center of $L$. This is `fixedCoordinate_of_face_unit` for every vector of that center in the relative space of $M$ modulo $G$.

Since $L$ is proper, its fixed center strictly contains the fixed center of $G$ by `inside_le_iff`. Orthogonal decomposition gives a nonzero vector $v$ of the former perpendicular to the latter. The condition `HeightBlock.FixedCoordinate` states that pairing the heights with $v$ is independent of the chamber at almost every point with nonzero density in each class. This property survives projection onto the relative space containing $v$ and simultaneous negation. The resulting convex hull lies in a translate of the kernel of the nonzero functional $\langle v,-\rangle$. This translate has zero volume by `volume_sub_mem_eq_zero`, so `projectedWeight_zero_of_inner` and integration give the desired vanishing. The argument only needs the common coordinate, regardless of how many distinct heights occur in other directions.
