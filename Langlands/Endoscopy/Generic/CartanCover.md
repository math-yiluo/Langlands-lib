# Integration along finite families of Cartan charts

`CartanCoverStatement` is a measure-theoretic lemma for reindexing the
Weyl sums used in the Fourier comparison of AGIKMS, *Local Intertwining
Relations and Co-tempered A-packets of Classical Groups*, Appendix D.3,
pp. 184–185. It applies to arbitrary measured spaces.

Take finitely many spaces \((X_i,dx_i)\) and a parameter space
\((\Omega,m)\). Each `CartanBranch` for \(i\) has a measurable region
\(V\subset X_i\), a measurable domain \(U\subset\Omega\), a lift \(l\)
taking \(m|_U\) to \(dx_i|_V\), and a measurable parameter map \(p\) with
\(p(l(w))=w\) on \(U\). Its measurable complex weight \(c\) is bounded
on \(V\). A `CartanCover` specifies finitely many branches for each
\(i\). Overlaps and empty families are allowed.

Given complex coefficients \(a_i\), integrable complex functions \(f_i\)
and a measurable complex parameter weight \(b\), suppose on each branch
that \(b\circ p\) is bounded on \(V\cap\{f_i\ne0\}\). Write \(P_i b\)
for the sum of \(1_V c(b\circ p)\) over the branches at \(i\). Write
\(T_a f\) for the sum of \(a_i 1_U (c\circ l)(f_i\circ l)\) over all
indices and branches. Then \(b T_a f\) is integrable and
\[
  \sum_i a_i\int_{X_i} f_i P_i b\,dx_i = \int_\Omega b T_a f\,dm.
\]
The two sums are `CartanCover.pull` and `CartanCover.push`. In the Weyl
application the coefficients are reciprocals of rational Weyl orders.
