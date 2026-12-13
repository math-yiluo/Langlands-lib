# Computing the trace in a compact factorization

`CoverInduced.trace_induced` gives the untwisted compact trace calculation for a closed subgroup \(P\) of a second countable locally compact totally disconnected Hausdorff group \(G\). Let \(K\) be a compact subgroup. Suppose multiplication sends \(d\nu(p)d\kappa(k)\) to \(d\mu(g)\) for the chosen Haar measures. For an admissible representation \(\rho\) of \(P\) with admissible smooth induction, the result is
\[
 \Theta_{\mathrm{Ind}\,\rho,\mu}(f)
 =\int_K \Theta_{\rho,\nu}\big(p\mapsto f(k^{-1}pk)\big)\,d\kappa(k).
\]
Here \(\rho\) already includes any desired normalization. The argument uses the finite-rank trace and the coset integration lemma `integral_eq_sum_quotient_out` from the twisted van Dijk calculation.

The test function `kernel` at \((x,y)\) is \(p\mapsto f(x^{-1}py)\). Its compact support follows by translating the support of \(f\) and restricting to a closed subgroup. `kernel_cov` describes translation in the first variable by \(P\). `kernel_left` and `kernel_right` show invariance under right multiplication in either variable by a common compact open subgroup \(J\) fixing \(f\) on both sides.

The integrated operator has image in the finite-dimensional space \(W\) of \(J\)-fixed vectors. Put \(H=J\cap K\), choose representatives \(r_i\) of the finite quotient \(K/H\), and write \(A(x,y)\) for the operator obtained by integrating the kernel against \(\rho\). Evaluation at the representatives gives a map \(R\) from \(W\) to tuples of vectors in the inducing space. The reverse map \(S\) sends a tuple \(b\) to the function
\[
 x\longmapsto \sum_i \kappa(H) A(x,r_i)b_i.
\]
Covariance and right invariance put this function in \(W\). Testing against linear functionals, left invariance, the multiplication formula for the measures and Fubini identify the integrated operator on \(W\) with \(SR\). The trace of \(RS\) is the same by `FiniteRankEnd.trace_ofFactorization`. Its diagonal blocks are \(\kappa(H) A(r_i,r_i)\). Summing their traces gives the displayed integral because the diagonal kernel is constant on each coset.
