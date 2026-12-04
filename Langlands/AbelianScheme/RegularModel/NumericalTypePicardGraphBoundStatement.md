# The cycle rank bound for torsion of a numerical Picard group

Let \(T\) be a numerical type with \(n\) vertices and \(e\) undirected
edges. Let \(\ell\) be prime and assume that each multiplicity \(m_i\)
and each positive off-diagonal entry \(a_{ij}\) have nonzero image in
\(\mathbb Z/\ell\mathbb Z\).
`NumericalTypePicardGraphBoundStatement` asserts that
\(\operatorname{Pic}(T)[\ell]\) is a finite-dimensional vector space
over \(\mathbb Z/\ell\mathbb Z\) and that its dimension is bounded by
the graph's cycle rank \(1+e-n\).

The source is the Stacks Project, *Semistable Reduction*, version
`ed88ff78`, literature ID `stacks-project-ed88ff78-semistable-reduction`,
SHA-256 `4e0302b02650015a5dae9fb1abb49656feb41326a66294098daecc736ea87b0c`.
Lemma 2.6 (tag 0C6X, pp. 4–6) bounds the torsion of the cokernel
of the intersection matrix. Its incidence calculation uses
coprimality with the multiplicities and the nonzero edge entries.
The numerical Picard group is a subgroup of that cokernel by
Lemma 4.3 (tag 0CE7, p. 11). The cycle rank is Definition 3.11
(tag 0C79, p. 8).
