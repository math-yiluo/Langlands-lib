# Integral restriction coordinates for multiplication

Let \(F\subseteq M\subseteq K\) be a tower of valued fields. Choose bases
of \(M/F\), \(K/M\), and \(K/F\) in which an element is integral exactly
when its coordinates are integral. The theorem
`integralRestrictionMultiplication` gives a single change of basis in the
general linear group over \(\mathcal O_F\). It conjugates the \(F\)-matrix
of multiplication by each \(a\in K^\times\) to the restriction of its
\(M\)-matrix, with the block order of `restrictionEmbedding`.

The proof uses the tower basis with the \(M\)-coordinates indexing the
blocks and the \(F\)-coordinates within each block. The entries of the
restricted matrix are the entries of multiplication by \(a\) in that
basis. The tower basis characterizes integrality by applying the two
coordinate tests successively. Hence each change-of-basis matrix between
the tower basis and the given integral \(F\)-basis has integral entries,
and the two matrices are inverses. The lemma
`exists_integralChangeOfBasis` provides an invertible integral matrix
for any two integral bases. Conjugation by this matrix preserves the
underlying linear operator, as expressed by
`toLin_conj_of_basisChange`. Applying this equality to multiplication
uses `restrictionTowerBasis`, whose order is that of the block
restriction embedding.

This is the integral coordinate comparison for the identifications used
by J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires : un lemme fondamental*, VI 4 and VII 1 (printed pp. 885–887).
