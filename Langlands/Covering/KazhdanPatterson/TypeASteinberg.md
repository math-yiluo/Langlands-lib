# The Steinberg presentation on the standard special-linear root coordinates

`typeASteinbergData` supplies the type \(A_r\) root indices and relators
to `SteinbergPresentation`. A root is an ordered pair of distinct
positions and its opposite reverses the pair. For nonopposite roots
\((i,j),(k,l)\), the commutator of the corresponding transvections has
one term at \((i,l)\) with parameter \(tu\) if \(j=k\), one term at
\((k,j)\) with parameter \(-tu\) if \(l=i\), and is the identity
otherwise. The rank-one branch uses the conjugation of a root by its
own signed Weyl word, which reverses the pair and multiplies the
parameter by \(-a^{-2}\).
`transvection_commutator_consecutive` and
`transvection_commutator_disjoint` give the matrix identities used in
the nonopposite commutator calculation.

`typeASteinbergProjection` sends the generators to their transvection
matrices in \(\operatorname{SL}_{r+1}(F)\). The two-position diagonal
matrices are the images of the torus words. Matrix induction using
these diagonals and the transvections proves surjectivity. The
projection factors through the quotient that imposes multiplicativity
of the torus words.

These choices specialize Steinberg, *Lectures on Chevalley Groups*,
Chapter 3, Lemma 15, printed pp. 19–20 (PDF pp. 32–33), and Chapter 6,
Theorem 8, printed pp. 43–45 (PDF pp. 56–58). The type A matrices
are those in Banks, Levy, and Sepanski, *Block-compatible metaplectic
cocycles*, §3, printed p. 146 (PDF p. 16).
[DOI 10.1090/ulect/066](https://doi.org/10.1090/ulect/066),
[DOI 10.1515/crll.1999.507.131](https://doi.org/10.1515/crll.1999.507.131)
