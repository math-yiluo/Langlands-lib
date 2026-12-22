# The rational comparison on inner Jacquet modules

`rationalFaceMap` specializes the signed face map to rational points and the open cell unit `rationalOppositeCellUnit`. Fix a standard parabolic $P_K=M_K U_K$ with opposite $Q$, a lift $n$ of the longest representative for $K$ and orders on the two sets of simple roots. Write $r$ and $s$ for their ambient and inner cardinalities. In inner degree $l$ the natural map is
$$
T_{M_K}(l)\,r_Q \longrightarrow r_{P_K}\,T_G(r-s+l),
$$
where $T$ denotes a terminal cokernel and both Jacquet functors take values on points of the Levi scheme via `leviRationalPointHomeomorph`. This construction is a step toward the opposite induction comparison of AGIKMS, Appendix B.2, Theorem B.2.3(5).

An intrinsic retained set $J$ in the Levi gives the ambient retained set $I=$ `innerFaceIndex` via the identification of simple roots with $K$. Thus $I\subseteq K$ and $|I|=|J|$. The unipotent membership formula `faceLevi_mem` identifies $U_I$ as the product of the image of the inner radical and $U_K$. For $A$ in `rationalAubertSupport` at $I$, `rationalFaceMap_surjective` gives surjectivity after applying the normalized inner Jacquet functor at $J$ in degree $s-|I|$. The theorem uses `innerCellMap`, which is precisely this application of the Jacquet functor.

Write $I',K'$ for the associated sets. The corrected graded vanishing and transition theorems imply surjectivity above the surviving grade. Together with the surviving support calculation, this yields `rationalFaceSections` by `exists_surviving_section`. Every terminal vector modulo $U_I$ has a representative from the coordinate with retained set $I'$ supported on $P_{I'}m^{-1}P_I$, for a lift $m$ of the longest representative for $I$.

Choose $m$ by `nestedLongestLift` so that $nm^{-1}\in M_K$. The face image is $K'$ and contains $I'$. Conjugation by $n$ takes $P_{K'}$ to $Q$, so `nestedCell_subset` puts the translated support inside $QU_K$. The range property of the open cell unit and the product formula for the radicals now give the result by `innerCellMap_surjective_of_section`.
