# Comparison of weak constant terms on norm-one points

`constantTerm_congr_normOne` compares ordinary constant terms of two functions that agree on the norm-one subgroup. Every rational character is trivial on the unipotent radical, so the representatives integrated in a constant term at a norm-one point remain in that subgroup. The normalized quotient integrals therefore agree there.

`normOneWeakConstantTermComparison` takes exponent decompositions of the two actual constant terms. It assumes that a positive point of the parabolic maps to the ambient norm-one subgroup and separates the two types of exponent in both decompositions. Precisely, the absolute value of each unnormalized character at the point equals the absolute value of the half modulus exactly when the normalized exponent has zero real part.

Restriction to norm-one points intertwines translation by this point. Each exponent component is a generalized eigenvector of the translation, and its restriction belongs to the generalized eigenspace with the same eigenvalue. Generalized eigenspaces for eigenvalues of the selected absolute value span a subspace disjoint from the span of the other generalized eigenspaces. Since the restricted ordinary constant terms agree, their components in the selected subspace agree. The selected components are the restricted weak constant terms.

The weak part is the one in Delorme's Definition 3.7. The comparison applies to the norm-one Levi pairings used with Lemma 3.8 and in the lower-rank comparison following (7.23). [Patrick Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023), 109107](https://doi.org/10.1016/j.aim.2023.109107).
