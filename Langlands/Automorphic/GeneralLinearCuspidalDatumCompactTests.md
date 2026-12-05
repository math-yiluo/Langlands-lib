# Averaged compact tests for general linear cuspidal data

For a fixed family of block realizations \(S_j\), let \(v(m)\) be the product of the evaluations of chosen vectors in the \(S_j\). Write \(H=P(\mathbb A_F)\cap K\). The theorem `exists_finiteDimensional_blockCoefficient_compact` places all translates \(m\mapsto v(m\,\operatorname{levi}(h)^{-1})\), for \(h\in H\), in one finite-dimensional subspace of the realized Levi coefficients.

The Levi projection of \(H\) lands in the product of the standard compact groups of the blocks. At each block, smoothness makes the orbit under the finite integral subgroup a finite set. Each vector in that set has a finite-dimensional orbit span under the infinite compact subgroup. The sum of those spans contains the full compact orbit. The evaluation map on the tensor product of the block spans has finite-dimensional range and takes pure tensors to the product evaluations.

`GeneralLinearCuspidalDatumCompactTestStatement` uses a polynomial \(p\) in the real linear coordinates of the infinite compact matrices and a continuous function \(b\) on the finite integral subgroup. It assumes \(b\) is right invariant under an open finite level contained in that subgroup. For \(a(k)=p(k_\infty)b(k_f)\), the theorem `exists_cuspidalDatumSection_compactPolynomialAverage` constructs a section of the fixed cuspidal datum with normalized slices
\[
(k,m)\longmapsto\int_H a(hk)\,v(m\,\operatorname{levi}(h)^{-1})\,dh,
\]
where \(dh\) is Haar probability. The finite-dimensional translate bound gives the coefficient hypothesis of `exists_smoothRealizedSection_compactPolynomialAverage`. The resulting realized section supplies the required left unipotent invariance and slice membership, along with smoothness and compact finiteness.

This is the compact-picture construction of angular tests for the unfolded pairings used in the proof of Mœglin–Waldspurger, *Spectral Decomposition and Eisenstein Series* (1995), II.1.12, pp. 99–100.
