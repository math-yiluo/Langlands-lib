# One translating element for the chart

`Chart.exists_kpLatticeAt_in_apartment` fixes a rational element \(d\)
such that every cocharacter of the building datum's split torus, conjugated
by \(d\), belongs to the chart apartment. Assume adjoint compatibility of
the Moy–Prasad Lie filtration. If a chart position admits `KPLatticeAt`
for some pair \((x,g)\), then it admits `KPLatticeAt` for a pair \((y,d)\).
The same \(d\) therefore works at every position admitting the comparison.

Choose a generic cocharacter \(\nu\) and a chamber whose closure contains
\(x\). The Iwasawa decomposition of `IwasawaDecompositionProof` gives
\(d^{-1}g=u n p\), with \(u\) in the unipotent radical for \(\nu\), \(n\)
in the normalizer and \(p\) in the chamber parahoric. The parahoric fixes
\(x\) by `parahoric_le_fixer_of_mem_facetClosure`. Equivariance of the
apartment map then gives \(g x=(du)y\) with \(y=n x\). Adjoint
compatibility identifies the two descriptions of the Lie lattices there.

For `KPLatticeAt.remove_unipotent`, fix a rational depth and write \(M\)
for the apartment lattice at \(y\) and \(L\) for the rational chart lattice
pulled back by \(\operatorname{Ad}(d)\). We have
\(L=\operatorname{Ad}(u)M\). By `FacetKPApartmentWeights` both lattices
are stable under the projections \(\pi_m\) for \(\nu\).
This condition on subsets of the rational Lie algebra is
`StableUnderWeightParts`. The lemma `graded_subset_of_unipotent`
compares two such subsets when the target is closed under addition
and contains zero.
The diagonal-block formula in `FacetProjectionProof` gives
\[
  \pi_m\operatorname{Ad}(u)\pi_m=\pi_m .
\]
For \(X\in M\) the left side applied to \(X\) lies in \(L\). Sum over
the finite weight support to obtain \(X\in L\). The same argument for
\(u^{-1}\) gives \(L\subseteq M\). This proves the desired comparison
with translating element \(d\) at the original depth, hence at every
rational depth.
