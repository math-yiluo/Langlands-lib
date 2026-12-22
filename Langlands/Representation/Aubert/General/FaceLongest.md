# Nesting of the surviving cells

Write $d_I$ for `longestRep cs I`, the longest of the minimal representatives for $W_I\backslash W$, and $I'$ for the associated set. If $I\subseteq K$, then
$$
d_Kd_I^{-1}\in W_K,\qquad I'\subseteq K'.
$$
Indeed, take an element $w$ of maximum length in $W$. A minimal representative $z=aw$ in its left coset for $W_I$ has maximum length among the minimal representatives. For any minimal $x$, length is additive on $a^{-1}x$ and on $a^{-1}z=w$, so maximality of $w$ gives the assertion. Uniqueness yields $z=d_I$. Applying this also to $K$ proves the product formula. Conjugating $W_I\subseteq W_K$ and using the product formula gives $W_{I'}\subseteq W_{K'}$ by `associatedSubsetLaws_proof`. Testing simple reflections gives the inclusion of labels.

For a Coxeter system on the actual relative Weyl group, suppose that $W_K$ is the image of the relative Weyl group in $M_K$. For any prescribed lift $n$ of $d_K$, `exists_nested_longestLift` uses the product formula to find a lift $m$ of $d_I$ with $nm^{-1}\in M_K$. The definition `nestedLongestLift` chooses such a lift together with both properties.

Suppose $P_K=M_K U_K$ and $Q=nP_{K'}n^{-1}$ contains $M_K$. The conclusion `nestedCell_subset` is
$$
nP_{I'}m^{-1}P_I\subseteq QU_K.
$$
The first parabolic conjugates into $Q$, the middle factor $nm^{-1}$ belongs to $M_K$, and $P_I\subseteq P_K$. The proof splits the last factor by the Levi projection. This is the support containment used for the Jacquet comparison between the normalized Aubert complexes in AGIKMS, Appendix B.1–B.2.
