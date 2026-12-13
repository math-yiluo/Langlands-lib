# Vanishing of smooth pure tensor residues from the compact-finite kernel identity

`KPThetaPlaceKernelSectionsOfKFinite` is the implication

\[
  \texttt{KPExceptionalGlobalKernelKFiniteStatement}
  \ \Longrightarrow\ \texttt{KPThetaPlaceKernelSectionsStatement}.
\]

`kpThetaPlaceKernelSections_of_kFinite` proves this implication. Its conclusion
concerns the full smooth section space. Only the global kernel hypothesis is
restricted to sections finite under the compact group at infinity. The proof
uses `kpEisensteinContinuationKFinite` on that smaller space.

This is a deduction concerning the pure tensor map of Kazhdan and Patterson,
[*Metaplectic forms*](https://www.numdam.org/item/PMIHES_1984__59__35_0/),
§II.1, pp. 109 and 113–114, and §II.2, p. 118, Theorem II.2.1. The conclusion
is the single-place vanishing underlying the factorization of that map. The
reduction by compact averaging below is internal to the formalization.

## Detecting vanishing by compact averages

`residue_intertwiner_eq_zero_of_archimedeanFinite` fixes a vector \(x\) in a
representation \(V\) of a group acting by right translations through \(j\).
Suppose the image of \(j\) commutes with the preimage \(B\) of the standard
compact group at infinity. In positive rank, assume \(\theta(Rx)=0\) for
every intertwiner \(R\) into the compact-finite sections. Take any intertwiner
\(T\) into the smooth sections. For a continuous weight \(a\) whose left
translates span a finite-dimensional space, form

\[
 R_a(v)(y)=\int_B a(b)T(v)(yb)\,db
\]

using probability Haar measure. Continuity on the compact group gives
integrability and hence linearity in \(v\). Commutation gives the intertwining
law. The average is a section by `kpExceptionalResidueCompactAverage` and is
compact-finite by `InfiniteCompact.isInfiniteSubgroupFinite_coverRightCompactKernelAverage`.
The same residue averaging theorem gives continuity of
\(b\mapsto\theta(Tx)(yb)\) and identifies its integral against \(a\) with
\(\theta(R_a x)(y)=0\). By `CompactHeightAverage.eq_of_finiteWeights` the
continuous function is zero. Evaluation at the identity proves the assertion
for every \(y\).

## The given pure tensor

Take all archimedean places for the initial exceptional set. At a remaining
place \(v\), a nonzero value of the original section gives a nonzero value of
its local factor. As in `KPThetaPlaceKernelSectionsReduction`, transport the
star character to the local split cover. The replacement factor \(\varphi\)
is the scalar value of a vector \(x\) in the resulting principal series.
`exists_rightTranslationIntertwiner_of_pureTensor` constructs the smooth
intertwiner \(T\). At \(x\) it supplies both the section with the updated
factors and the rational torus sum \(Tx\), with the required level property.

In rank zero the local long integral is the identity on functions, so
\(\varphi=0\), hence \(x=0\). Homogeneity of the residue gives the result.
In positive rank the exceptional character gives the root inequalities for
convergence of the local intertwining operator \(I\). Transporting the
vanishing integrals to the inversion coordinates and applying
`HasKPIntertwiningIntegral.apply_eq_zero_of_integral_eq_zero` gives \(Ix=0\).

The local embedding commutes with \(B\) by `mem_localCommutant_of_eq_ofInfinite`.
It remains to show \(\theta(Rx)=0\) for each compact-finite intertwiner \(R\).
Restrict the given continuation identities, meromorphy and residue limits to
compact-finite sections. The global hypothesis and the compact-finite
continuation theorem give, by `exists_longMap_kFinite`, a linear map with
the long Weyl transformation law, translation covariance and the same kernel
as \(\theta\) on this space. By `longMap_eq_zero_kFinite` it kills \(Rx\)
because \(Ix=0\). Kernel equality and the averaging argument now give
\(\theta(Tx)=0\) for the specific torus sum constructed above.
