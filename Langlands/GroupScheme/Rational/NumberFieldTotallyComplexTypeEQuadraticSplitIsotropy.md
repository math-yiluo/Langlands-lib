# Quadratic splitting and isotropy in the exceptional E series

Let \(F\) be a totally complex number field and \(K/F\) a quadratic Galois
extension. `NumberFieldTotallyComplexTypeEQuadraticSplitIsotropyStatement`
says that a simply connected group over \(F\) with actual Cartan matrix
`CartanMatrix.E n` for \(n\ge 3\) is isotropic if it has a split maximal
torus over \(K\). This includes the exceptional types \(E_6\), \(E_7\) and
\(E_8\), which are the cases of Platonov and Rapinchuk, *Algebraic Groups
and Number Theory* (1994), §6.8, Lemma 6.31, printed pp. 379–380.

The proof selects vertices zero and two. Their Cartan submatrix is A₂
by the formula for `CartanMatrix.E n`. More generally,
`TitsIndexData.not_isAnisotropic_of_quadraticSplit_cartanFaceA2` works
with any such selected pair of simple roots. If the ambient group were
anisotropic, the descended centralizer construction would give a simply
connected closed subgroup of split type A₂ over the same extension.
Its split rank over \(F\) would also be zero. Its anisotropic quadratic
type A presentation realizes it as the special unitary group of a
three-dimensional Hermitian form. The Hermitian isotropy theorem over
totally complex number fields gives positive split rank, a contradiction.
