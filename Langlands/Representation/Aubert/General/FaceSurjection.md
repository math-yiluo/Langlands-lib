# Surjectivity on inner Jacquet modules

`Comparison.innerCellMap` applies an inner normalized Jacquet functor to the signed comparison `cellMap`. This is a step toward the comparison for opposite parabolics in AGIKMS, Appendix B.2, Theorem B.2.3(5).

Let $I\subseteq K$ be retained sets in the ambient root system $\kappa$. Write $I',K'$ for the associated sets. Suppose the face embedding of the inner labels $\iota$ has image $K'$, the chosen lift $n$ of the longest representative for $K$ conjugates $P_{K'}$ to $Q$, the Levi at $K$ lies in the comparison Levi, and the relative Weyl groups of the Levis have the prescribed images. Use $P_K$ for the coarse Jacquet functor and $Q$ for the unit's induction. Suppose the unit covers the Jacquet classes of sections supported on $QU_K$. Assume also the following.

* The radical $U_I$ is the product of the image of the inner radical $V$ and $U_K$ in the comparison chart. Both $U_I$ and $V$ are limits of compact subgroups.
* At $I$ one has the Bruhat cover, surjectivity of the incoming differentials in grades above the surviving grade at terminal degree, and the surviving support hypotheses for each lift of the longest representative for $I$.

Then `innerCellMap_surjective` gives surjectivity on vectors in inner degree $|\iota|-|I|$ and hence ambient degree $|\kappa|-|I|$.

To prove this, lift the desired double class to an ambient terminal vector. Apply `exists_surviving_section` to its $U_I$-class using `nestedLongestLift`. The section has support in $P_{I'}m^{-1}P_I$ with $nm^{-1}\in M_K$. Its translate is supported on $QU_K$ by `nestedCell_subset`. Monotonicity gives $I'\subseteq K'$, so `exists_faceIndex` places its coordinate on the chosen face. The general criterion `innerCellMap_surjective_of_section` now uses `cellMap_range` to lift the section's terminal class modulo $U_K$. Passing to $V$ gives the required preimage because `doubleClass_eq_of_mk_eq` takes equality modulo $U_I$ to equality in the iterated quotient by applying `expand` with conjugating element $1$.
