# Constant regular slice coefficients on the two projected classes

`Langlands.Endoscopy.Tempered.OrdinarySliceMassStatement` is a derived
step in comparing the regular terms of the character expansions in
[AGIKMS, Appendix D.4, pp. 188–189](https://arxiv.org/abs/2410.13504v3).
It describes how the change of measure on a Cartan affects the slice
coefficients when the endoscopic group is a product.

Work over a nonarchimedean local field of characteristic zero with
algebraic closure \(K\). Take compatible kernels \(P,P,Q\) for an
ordinary context from \(G\) to \(H\) with quasi-split group \(G\).
Suppose \(H\) projects to two connected reductive groups \(L,R\)
and the projections give product coordinates on every scheme of
points. Their differential is a continuous linear equivalence \(e\).
Assume convergent orbital integrals for the factor kernels \(A,B\),
compact normalization for all four kernels, product ambient Haar
measure and the orthogonal sum identity for the pairings. All kernels
use the same additive character. Fix ordinary geometric data and
regular source and factor rows, and take exponential charts at zero
for \(G,L,R\).

For a row \(X\), `KernelRows.MassSlices` requires a nonzero mass
\(m_j\) at each term in the sense of `FrameMass`, using the inclusion
of its Lie Cartan and the kernel's centralizer measure. Put
\(d_j=|D(X_j)|^{1/2}\), the `lieDiscriminantFactor`. For every extra
weight function \(w\) it requires regular slices for the row with
weights \(d_j m_j w_j\), at the specified scale and with coefficients
\(a\mapsto w_{J(a)}\) for the given index map \(J\).

Fix an ordinary row, representative systems for the stable classes of
the two projections of its target point, and a source term with frame
mass \(m\). Assume `MassSlices` for both factor rows at the same scale,
with their own germs and index maps. Then their masses are constant,
say \(b_1,b_2\), and
\[
                         m=b_1 b_2 .
\]
The original factor rows have regular slices with coefficients
\(1/b_1\) and \(1/b_2\) respectively. This statement takes the
weighted slice formulas as hypotheses.
