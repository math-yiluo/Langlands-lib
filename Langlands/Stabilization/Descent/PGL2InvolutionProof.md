# The two cosets and stable classes on the projective involution chart

`Langlands.Stabilization.Descent.pgl2Involution` proves
[`PGL2InvolutionStatement`](PGL2Involution.md) over any characteristic-zero
field `k` in universe zero. The calculation concerns groups of field points.
Here \(M=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)\),
\(D=\operatorname{diag}(1,-1)\), \(A_t=tI+M\) and brackets denote
projective classes. The parameter satisfies \(t^2+1\ne 0\).

## The two signs

The lower left entry shows that \(M\) is nonscalar. The identity
`PGL2ScalarGraph.swapMatrix_sq` gives \(M^2=-I\), so \([M]\) has order two.
Comparing the first columns in \(gM=Mg\) forces the two diagonal entries of
\(g\) to agree and the upper right entry to be the negative of the lower
left. Conversely, every invertible \(aI+bM\) commutes with \(M\). Their
projective image is `torus k`. The lemma `PGL2Involution.mk_mem_torus`
allows this test on any lift, since two lifts differ by a central factor.

A projective class \([g]\) centralizes \([A]\) precisely when
\(gAg^{-1}=cA\) for some unit \(c\). For \(A=M\), taking determinants
and cancelling \(\det M\) gives \(c^2=1\). The identity realizes the
positive sign and direct multiplication gives \(DMD^{-1}=-M\).
If \(g\) realizes the negative sign, \(gD\) centralizes \(M\). Thus
`full k` consists exactly of the classes \(x\) for which \(x\) or
\(x[D]\) belongs to the torus. Since \(D\) has unequal diagonal entries,
\([D]\) lies outside the torus. The relative index criterion
`Subgroup.relIndex_eq_two_iff_exists_notMem_and` now gives
`Nat.card (Components k) = 2`.

For \(g=aI+bM\), multiplication gives
\(DgD^{-1}g=(a^2+b^2)I\), so conjugation by \([D]\) acts by inversion
on the torus. The point \([A_1]\) witnesses that the action is nontrivial,
as follows from its centralizer below.

## Centralizers on the chart

We have \(A_0=M\). For any allowed \(t\), the lemma
`PGL2Involution.commutes_nearby` cancels the scalar term in
\(gA_t=A_tg\), leaving \(gM=Mg\). If \(t\ne 0\) and
\(gA_tg^{-1}=cA_t\), invariance of trace gives \(2t=c(2t)\). Hence
\(c=1\) and the projective centralizer is exactly the torus. In particular,
\([A_1]\) belongs to the torus and does not commute with \([D]\).

## One rational class throughout the chart

Put \(L=\overline{k}\) and suppose that `Stable` holds between \([A_t]\)
and \(b\). Lift the projective conjugator to \(Y\in\mathrm{GL}_2(L)\).
The torus condition and `mk_mem_torus` show that
\(Y\sigma(Y)^{-1}\) commutes with \(M\) for every \(k\)-automorphism
\(\sigma\) of \(L\). Rearranging gives
\[
  \sigma(Y)^{-1}M\sigma(Y)=Y^{-1}MY.
\]
Thus each entry of the matrix on the right is fixed, including when \(t=0\).
Since \(L/k\) is Galois, `InfiniteGalois.mem_range_algebraMap_iff_fixed`
places each entry in the image of \(k\). The resulting matrix \(N\) over
\(k\) has nonzero determinant by compatibility with scalar extension.
It is nonscalar since its extended projective class is conjugate to
\([M]\ne 1\), and \(N^2=-I\) by injectivity of scalar extension.

In `cyclic_basis`, take \(X\) with columns \(v,Nv\). If the lower left
entry of \(N\) is nonzero, take \(v=e_1\). Otherwise, if the upper right
entry is nonzero, take \(v=e_2\). In the diagonal case take
\(v=e_1+e_2\), since the diagonal entries must be distinct. Each choice
makes \(X\) invertible. The equality \(N^2v=-v\) gives \(XM=NX\).
Over \(L\), this means \(YX\) commutes with \(M\), hence with \(A_t\).
Consequently
\[
   XA_tX^{-1}=Y^{-1}A_tY.
\]
After projectivizing, the right hand side represents the image of \(b\).
Scalar extension on projective classes is injective because a lift that
becomes central commutes with every extended ground-field matrix, and the
map on lifts is injective. Thus \([X]\) gives rational conjugacy to \(b\).
Conversely, if \(b=x[A_t]x^{-1}\) over \(k\), the image of \(x^{-1}\)
in the projective group over \(L\) supplies the witness for `Stable`.
It is Galois fixed, so every required ratio is the identity.
