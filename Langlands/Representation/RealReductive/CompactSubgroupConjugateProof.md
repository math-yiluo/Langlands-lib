# Compact subgroups are conjugate into the Cartan fixed subgroup

`Langlands.RealReductive.compactSubgroupConjugate` proves
`CompactSubgroupConjugateStatement R` for every linear real reductive group
`R`. The conjugator is in the positive definite part of the faithful
regular matrix realization.

The compact image of the given subgroup lies in the closed self-adjoint
polynomial matrix hull. The theorem `exists_conj_unitary` gives a
conjugator in that hull by minimizing a trace energy on its positive
cone. Its polar decomposition in the hull has the form `a k`, with `a`
positive definite and `k` orthogonal. Conjugation by `k` preserves the
orthogonal group, so `a` is also a conjugator. The image of `G` is open
in the hull, and `positivePower_mem_openSubgroup` places `a` in that
image along the path `t ↦ aᵗ` from the identity. Pulling `a` back along
the regular realization gives the required element of `G` since the
orthogonal preimage is `R.maximalCompact`.

Mostow, *Self-adjoint groups*, Theorem 3.1, printed pp. 47–48, gives the
conjugacy theorem and explains Cartan’s use of the positive definite
Hermitian realization of the quotient
(`provided-5f1e15cecfb548442c95672963225326a5c335720f06432665e0053e9be8aec7`,
SHA-256 `d0e15b79cabf9ac988acf53366362740aa6d1ca36e7bbe10ec185737065b0bf8`).
The polar passage uses the one-parameter powers of Borel, *Lie Groups and
Linear Algebraic Groups, I. Complex and Real Groups*, §6.3, printed p. 43.
Borel states maximal compact conjugacy under the identity component in
§6.7, printed p. 47 of the retained copy
(`borel-lie-groups-linear-algebraic-groups-2000`, SHA-256
`784f2fc696cc43c5e4375b8d1414439cce180a7273caa620aa27a9c4d8d1809c`).
