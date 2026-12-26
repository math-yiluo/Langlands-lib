# Proof of the nilpotent contraction in the unitary Lie algebra

`Langlands.Endoscopy.UnitaryRegular.unitaryNilContraction` proves
`UnitaryNilContractionStatement` by applying `Tempered.gradedContraction`
with identity coordinates on vectors and matrices. It uses the isotropic
flag coordinates `UnitaryFlag.coords` of the signed antidiagonal form
and the ring \(M=M_n(\mathcal O_E)\) of matrices integral for the
spectral valuation on \(E=F(\sqrt a)\).

**Grading.** Complete the nilpotent element \(x\) to a triple
\((x,h,f)\) in the Lie algebra by `Generic.UnitaryLowerRank.triple`.
`Tempered.relativeWeights` is applied with the half trace
`NilConvergence.halfTrace`, closure under commutators
`NilConvergence.comm` and the separating trace pairing
`NilConvergence.nondegenerate`. It shows three things. The eigenspaces
\(W_j\) of \(h\) span the natural module and are independent. The element
\(x\) raises the filtration by two. Every element of the Lie algebra
that raises the filtration by one is a bracket \([x,y]\) with \(y\) in
the Lie algebra. `UnitaryFlag.orthogonal` makes \(W_i\) and \(W_j\)
orthogonal for the form when \(i+j\neq 0\).

**Compact subgroup and lattice.** Take for \(K\) the isometries whose
matrix and inverse matrix are both integral. The spectral norm is
invariant under the conjugation of \(E/F\), so
`QuasiSplitUnitary.exists_integral_reduction` makes \(K\) reduce
isotropic lines (the private lemma `NilContraction.reduces`).
`UnitaryFlag.nd` and `UnitaryFlag.center` give nondegeneracy and the
anisotropic middle. The ring \(M\) contains the matrices of \(K\) and
every degree projector, since the entries of a degree projector are
\(0\) and \(1\). The spectral norm extends the norm of \(F\), and
\(\lVert p\rVert<1\) because \(p^h\to 0\). Hence \(M\) is stable under
multiplication by \(p\). The norms \(\lVert p\rVert^j\) decrease
strictly in \(j\in\mathbb Z\), so the integer powers of \(p\) are
distinct.

**Torus.** Let the weights satisfy \(d_{i^{\rm rev}}=-d_i\). Then the
diagonal matrix \(u\) with entries \(p^{d_i}\) is an isometry (the
private lemma `NilContraction.torus`). Its entries lie in \(F\) and are
fixed by the conjugation. So in the \(i\)-th summand of the signed form
the two factors \(p^{d_i}\) and \(p^{d_{i^{\rm rev}}}\) multiply to one.
For each \(k\in K\) the element \(k^{-1}uk\) of the unitary group
satisfies \(k\,(k^{-1}uk)=u\,k\). This is the last hypothesis of
`gradedContraction`, whose conclusion is the statement.
