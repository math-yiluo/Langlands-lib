# Canonical transvection lifts and their monomial conjugation

A transvection is an additive one-parameter subgroup. If \(e\) is
nonzero in the field and kills the central kernel, the power of any
lift of the transvection with parameter \(a/e\) gives a lift at \(a\).
It is independent of the choice by equality of powers above the same
point. Conjugation which acts linearly on the root parameter acts by
that same scalar on the canonical lifts. In particular, the lifts
of a fixed root group commute. Applying the power to the product of
the divided parameters gives the homomorphism law for
`transvectionPowerHom`. Every homomorphic lift of that root group has
these values.

For a monomial matrix, the permutation sends positions \(i,j\) to
\(w(i),w(j)\) and the diagonal part multiplies the parameter by the
ratio \(d_i/d_j\) of its column units. The diagonal formula follows
entrywise, and permutation conjugation uses the Library's formula.
In the Weyl word, the opposite root is scaled by the reciprocal ratio.
The three conjugated root factors thus give the Weyl word with the
scaled parameter. `powerMonomialLiftData` uses these lifts to obtain
the simple Weyl and coroot lifts.

This is a finite-exponent construction of the root and Weyl lifts used
by Banks, Levy, and Sepanski, *Block-compatible metaplectic cocycles*,
§1, printed pp. 134–138 (PDF pp. 4–8), and §2, Lemma 1, printed p. 140
(PDF p. 10). The same-root central defect still depends on the extension.
[DOI 10.1515/crll.1999.507.131](https://doi.org/10.1515/crll.1999.507.131)
