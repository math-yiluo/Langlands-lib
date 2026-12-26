# Coordinates on a refined Jacquet cell

The product integral used in the archimedean induction-in-stages argument for AGIKMS, Theorem 1.8.1 and §§2.1–2.3, requires coordinates on the full cell. This construction follows from `ParabolicPair.refinement_nilradicalSubgroup`, Cartan conjugation and the continuous Levi projection.

Let $Q$ be a parabolic pair of the zero Levi of $P$. For Jacquet cells $a,c,d$, `CellProduct.Opposites Q a c d` requires that the three opposite groups are the opposite radicals for $Q,P,P[Q]$ respectively and that the representatives satisfy $w_d=w_c w_a$. Here $P[Q]$ denotes the refinement. Then `Opposites.mem_iff` identifies membership in the domain of $d$ with the existence of $y$ in the domain of $a$ and $n$ in the domain of $c$ such that

$$
g=w_c y w_c^{-1} n.
$$

Indeed, the Cartan involution takes each opposite radical to the corresponding positive radical and commutes with the embedding of the zero Levi. Thus the positive factorization gives the product of the inner and outer opposite radicals in this order. Conjugating by $w_d$ gives the displayed formula because $w_a$ normalizes the outer opposite radical. Taking either factor to be the identity gives the two subgroup inclusions. If the outer character on $w_c y w_c^{-1}$ agrees with the inner character on $y$, `Opposites.product` supplies `CellProduct a c d ψ χ`.

For any such `CellProduct` satisfying `Opposites`, `homeomorph` realizes its chart as a homeomorphism. Conjugate $g$ back by $w_c$ and project to the Levi of the opposite outer parabolic to recover $y$. Left cancellation then recovers $n$. These formulas prove uniqueness and continuity of both inverse coordinates. The first inverse coordinate is multiplicative by the homomorphism property of the Levi projection (`fst_mul`).
