# The cuspidal endpoint test

For the symmetric derivative in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix C.2–C.3, the prescribed outside type is $\tau\boxtimes (\tau^\sigma)^\vee$. The order of the upper Jacquet factors matters. For an increasing segment $\Delta=[\rho,\nu^{a-1}\rho]$ and an irreducible supercuspidal test $\tau$, `SegmentPieces.outer_iff` proves that the outside product in a symmetric Jacquet decomposition is equivalent to this type exactly when
$$
\tau\simeq\nu^{a-1}\rho,\qquad (\tau^\sigma)^\vee\simeq\rho.
$$
Here $\sigma$ is a continuous involution of the $p$-adic field and the representation in the second test is the smooth contragredient pulled back along entrywise $\sigma$.

`CuspidalRealization` compares a datum with an actual representation by choosing a representative of the class, a rank equality and an equivalence after transport. `unique` uses equality of isomorphism classes to compare two realizations, including when their carrier universes differ. `SegmentModel.singleton` obtains a realization from a length-one segment quotient. The predicate `Endpoints` requires realizations for the last and first members as displayed above.

`SegmentModel.pieces_of_rank` ensures that a decomposition exists when $d$ is the cuspidal rank. The degree equality forces the middle rank to be divisible by $d$ and the nonvanishing criterion applies. Given a decomposition, uniqueness of irreducible admissible external factors separates a match into its two components. The pinned dual equivalence supplies admissibility and irreducibility of the conjugate dual. Since the high piece is then supercuspidal, `SegmentModel.supercuspidal_iff` forces both outside lengths to be one, giving the two endpoint realizations. Conversely the rank equality in the first-member realization forces the same length one. Comparing singleton realizations and tensoring their equivalences proves the product match.
