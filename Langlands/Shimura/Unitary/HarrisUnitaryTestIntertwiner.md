# A coefficient intertwiner from the product test at infinity

The Harris real unitary matrix model is defined for all \(n \in \mathbb{N}\).
For \(n \geq 1\) the distinguished factor is \(U(n-1,1)\) with maximal
compact subgroup \(K_1=U(n-1)\times U(1)\). It is noncompact for \(n \geq 2\).
At \(n=0\) the matrix groups are trivial. Write \(K_c\) for the product of
the other factors, which are compact.

Let \(\sigma\) be a continuous Hilbert representation, let \(M\) be a
finite-dimensional coefficient type of \(K_c\) with continuous matrix
coefficients, and let \(Y\) be the integrated operator for a continuous,
compactly supported \(K_1\)-bi-finite test on the distinguished factor.
The theorem `exists_harrisCoefficientHom_of_characterIntegral` starts with
a vector whose average against \(\operatorname{tr}M(c)\) has nonzero image
under \(Y\). It constructs a nonzero \(K_c\)-equivariant map from \(M^\vee\)
to the ambient maximal-compact-finite vectors.

The complementary factors commute with the distinguished factor, so \(Y\)
commutes with \(\sigma(c)\). The coefficient character is the character of
\(M^\vee\) evaluated at \(c^{-1}\). The compact-character integral lemma
therefore gives an intertwiner with image in the range of \(Y\). Left
translates of the test span a finite-dimensional space because of
bi-finiteness. The integrated finite-vector lemma puts the range of \(Y\)
among the \(K_1\)-finite vectors. To see finiteness for the full compact
group, take a basis of \(M^\vee\) and sum the \(K_1\)-orbit spans of its
images. Equivariance and the factorization of the full compact group
show that this finite-dimensional sum contains every full compact orbit
of an image vector.

This is a linear algebra step toward the use of Euler–Poincaré tests in
Clozel, *Représentations galoisiennes associées aux représentations
automorphes autoduales de GL(n)* (1991), proof of Proposition 4.11(ii),
pp. 129–130. The construction uses the compact-character intertwiner
lemma and the integrated finite-vector lemma directly.
