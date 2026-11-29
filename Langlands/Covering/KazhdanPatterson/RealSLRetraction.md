# The Iwasawa deformation of the real special linear group

The real Iwasawa coordinates give a unique factorization \(g=nak\), with upper unipotent \(n\), positive diagonal \(a\) and orthogonal \(k\). For determinant-one \(g\), the orthogonal factor has determinant one because the triangular factor has positive determinant. The logarithms of the diagonal entries of \(a\) sum to zero.

The deformation multiplies the entries above the diagonal of \(n\) by \(t\), multiplies the diagonal logarithms of \(a\) by \(t\), and leaves \(k\) fixed. It stays in the special linear group and has orthogonal coordinate \(k\) throughout, by uniqueness of the Iwasawa factorization. At zero it gives the orthogonal coordinate, and at one it gives the original matrix. The deformation fixes every special orthogonal matrix. The construction uses the continuous coordinates of `Langlands.Global.RankinSelberg.RealIwasawa`.

This deformation supplies the subgroup retraction for extending the compact spin covering to real special linear matrices. The real double spin covering appears in Kazhdan and Patterson, *Metaplectic forms*, §0.1, p. 42 (PDF p. 9). [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
