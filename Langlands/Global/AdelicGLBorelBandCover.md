# Compact rational reduction of adelic Borel norm bands

The map `rationalUpperTriangular` applies the number field's diagonal
embedding to each entry of a rational upper triangular invertible matrix.
Each diagonal idele of the resulting adelic matrix is principal.

For \(0<\ell\), the theorem `exists_isCompact_borelBandCover` gives a compact
set of representatives for upper triangular adelic matrices whose diagonal
idele norms all belong to \([\ell,h]\), modulo left multiplication by the
rational Borel. The proof first multiplies on the left by a rational diagonal
matrix so that every diagonal idele lies in a fixed compact set of idele
representatives. The resulting matrix is the product of a unitriangular
matrix and its diagonal. The compact reduction of the upper unitriangular
group supplies a second left multiplier, this time rational unitriangular.
The reduced matrix lies in the product of the compact unitriangular and
diagonal images. The unitriangular embedding is continuous because the inverse
is the adjugate, and the diagonal embedding is continuous on both the entry
and inverse entry coordinates.
