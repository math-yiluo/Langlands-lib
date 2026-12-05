# Regular torus displacement in Cayley coordinates

Let \(t\) be a similitude point whose geometric matrices are diagonal. The map `inverseConjugationTensor` is conjugation by \(t^{-1}\) on \(S \otimes_{\mathbb Q} A\). For a diagonal component with entries \(a_k\), it multiplies the \((k,l)\) entry by \(a_l/a_k\). Conjugation commutes with the chart involution because \(t\) is a similitude. Thus `displacementTensor`, which subtracts this conjugation from the identity, preserves strict upper skew tensors and each superdiagonal space.

If the entries in each diagonal component of \(t\) are pairwise distinct, the factor \(1-a_l/a_k\) is nonzero for every strict upper entry. This proves injectivity on the skew space by the injectivity of geometric coordinates. When \(A\) is finite-dimensional over \(\mathbb Q\), it gives the linear equivalences `upperSkewDegreeDisplacementEquiv` on the superdiagonal spaces.

For a positive chart size and a characteristic zero coefficient field \(S\), `cayleyDisplacement` expresses \(u\mapsto t^{-1}u^{-1}tu\) in the upper unipotent Cayley chart. If two skew inputs agree below degree \(d\), `cayleyDisplacement_diff_mod` identifies the difference of the outputs modulo degree \(d+1\) with the linear displacement of the input difference. The proof uses the tensor congruences for inversion and multiplication in `KottwitzSatakeCayleyFiltration`. The Cayley map contributes a factor of two to the differences before these operations, and the inverse Cayley map cancels it.

The linear displacement is the entrywise linear term of the upper unipotent change of variables in Cartier, *Representations of \(p\)-adic groups: a survey*, §4.2 (B), printed pp. 147–148. The Cayley congruence is derived from the tensor operations in the unitary chart.
