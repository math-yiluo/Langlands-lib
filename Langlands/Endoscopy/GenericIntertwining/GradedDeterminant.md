# Determinants on the grades of a central cocharacter

This is a construction of characters for the same-Levi reduction of AGIKMS v3, §§2.1–2.3. It uses the split matrix coordinates of Appendix A.3 and the weight pairing underlying the normalization of §1.7 and Appendix A.6.

Fix a faithful frame, a subgroup $T$ and a cocharacter $x$ central in $T$. Suppose the splitting field has an integer character of its units nonzero on $\varpi$. Comparing matrix entries in the commutation relation with $x(\varpi)$ shows that every nonzero entry stays within one grade of $x$. Indeed, equality of powers of $\varpi$ implies equality of their exponents by the integer character.

`gradeRows` keeps the rows of a given grade $a$ and replaces all other rows by those of the identity. The support calculation shows that this operation respects multiplication on $T$. Taking determinants gives a unit-valued character `gradeDet`, since the source is a group. `gradedDet` multiplies these characters raised to the integral powers $a$. It is continuous for a continuous frame over a topological field with continuous ring operations and a topological group. Continuity of the inverse coordinate follows by inversion in the source group.

On the torus element $y(s)$, the determinant on grade $a$ is $s$ raised to the sum of the exponents of $y$ in that grade. Summing first over the grades gives the pairing of the two full lists of exponents. `gradedDet_torus` computes it as $\langle x,y\rangle$ for the linear kind and $2\langle x,y\rangle$ for the other kinds. The second contribution is the reversal of the first with both signs changed. Any middle zero contributes nothing.
