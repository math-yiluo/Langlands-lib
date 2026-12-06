# Cartan data from geometric diagonalization

`HasGeometricDiagonalization` says every integral level double coset
contains a point whose matrices at all geometric labels are diagonal.
At a prime unramified in \(K\), `base_hasGeometricDiagonalization`
applies the base chart Cartan decomposition and extends the entries of
its diagonal matrices to the geometric field.

`IwasawaExponents.exists_cocharacter_rightTranslate` normalizes a
diagonal point \(g\) by using its Iwasawa decomposition \(gk=tu\).
The diagonal point \(d=g^{-1}t\) has the same diagonal entries as \(k=du\)
since \(u\) is upper unitriangular. Likewise \(d^{-1}\) has the same
diagonal entries as \(k^{-1}=u^{-1}d^{-1}\). Thus \(d\) belongs to the
integral level, and the cocharacter point \(t\) belongs to \(gJ\).

`cartanDatumOfGeometricDiagonalization` works over a field with a
rational-algebra embedding into the geometric field. It takes positive
matrix size, the integral level, Iwasawa exponents, the Frobenius power
fixing the embedded field, representatives of fixed cocharacters, and
integral lifts of the fixed Weyl elements. It assumes geometric
diagonalization and that each double coset is a finite union of left
level cosets.

The construction chooses a representative for each dominant fixed
cocharacter. To prove these representatives cover the double cosets, it
diagonalizes, normalizes by Iwasawa decomposition, and then conjugates
by an integral Weyl lift that sorts the fixed exponent. The geometric
minor bound supplies the dominance estimate for each coset.

`baseGeometricCartanDatum` and `extensionGeometricCartanDatum` specialize
the construction to positive matrix size, a rationally finite-dimensional
algebra, a prime unramified in \(K\), and Iwasawa exponents at the
respective levels. The base case uses `base_hasGeometricDiagonalization`,
and the extension case takes geometric diagonalization as input.
Openness of the level makes its quotient discrete. For a representative
\(t\), the map \(k \mapsto ktJ\) from the compact level has finite image
in that quotient, giving the required coset finiteness. These are the
Cartan data used in the triangular step of Cartier, *Representations of
\(p\)-adic groups: a survey*, Corvallis Part I (1979), §4.2.
