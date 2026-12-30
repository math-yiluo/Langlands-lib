# Frobenius equivariance of geometric reduction

Let \(F\) be a nonarchimedean local field with residue field \(k\) of
order \(q\). Put \(K=F^{\mathrm{sep}}\) and let \(O\) be its spectral
valuation ring. For a model \(N\) over the integers of \(F\),
`GeometricReduction.exists_geometric_map` embeds the residue points of
\(N_O\) into the geometric points of the special fibre of \(N\).
If two integral sections have generic points related by a lift of
arithmetic Frobenius, the corresponding images of their reductions
are related by the \(q\)-power automorphism of the algebraic closure of \(k\).
This gives the equivariance needed in `GeometricReductionStatement`.

First work over a general extension of local domains, with compatible
integer and fraction field automorphisms. By
`integralPointMap_coefficientConjugateSection` and injectivity of generic
evaluation, the two sections are coefficient conjugates. Transport their
reductions by the inverse of `specialFibreBaseChangeIso`. The resulting
points on the scalar extension of the original special fibre are conjugates
by `residueBaseChangePoint_coefficientConjugateSection`.

Given a residue field isomorphism over the ground residue field, use
`baseChangeCoeffEquiv` followed by the induced map of coefficient points.
This composite is injective since the inverse field isomorphism induces a
left inverse on coefficient points. Functoriality carries the residue
automorphism to its conjugate under the isomorphism, which still acts by
\(q\)-th powers. Finally take the integer automorphism from `integerAut`
and the residue isomorphism from `SepClosed.residueClosureEquiv`. Its
compatibility with base residues gives precisely the required algebra
structure.
