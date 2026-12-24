# The twist factor of a normalized Weyl integral

`WeylTwistStatement` is a consequence of the integral formula and normalization in AGIKMS, §1.7, “Normalized intertwining operators”. It gives the factor contributed by the unpaired operator when comparing a representation with its determinant twist, as needed for the even orthogonal case of Remark D.2.2. The calculation works for any open-kernel character \(\chi:G\to\mathbb C^\times\) trivial on the target radical.

Let \(G\) be a totally disconnected locally compact Hausdorff group, \(P\) a closed subgroup and \(\delta\) the smooth character used in normalized induction. Suppose \(\sigma,\tau\) are representations of \(P\), with \(\tau\) smooth, and \(e\) is a linear equivalence satisfying
\[
 \chi(p)e(\sigma(p)v)=\tau(p)e(v).
\]
There is a \(G\)-equivalence \(E\) from the \(\chi\)-twist of the induction of \(\sigma\) to the induction of \(\tau\), given by \(Ef(g)=\chi(g)e(f(g))\).

For a representative \(w\in G\), `WeylKernel` fixes subgroups \(N,N'\), a measure on \((w N w^{-1}\cap N')\backslash N'\), a deformation \(d(z,x)\) with \(d(0,x)=1\), and a scalar factor \(k(z)\). `Realizes` requires each coefficient \(\ell(Af(g))\), with \(\ell\) in the smooth dual, to be the value at zero of a function analytic on a neighborhood of each point of a common connected set. On a nonempty open subset of that set the function is
\[
 k(z)\int_{(w N w^{-1}\cap N')\backslash N'}
 d(z,w^{-1}ng)\,\ell(f(w^{-1}ng))\,dn.
\]
Descent to the quotient and scalar integrability there are part of the hypothesis. In the intended application the deformation comes from a flat section on a complex line, and the factor includes the inverse normalization. The statement assumes this analytic realization.

If \(A\) on the first family of sections and \(B\) on the second have this realization with the same data, and \(N'\subseteq\ker\chi\), then
\[
 B(Ef)(g)=\chi(w^{-1})\chi(g)e(Af(g)).
\]
In particular the factor at the representative survives after extracting the twist at \(g\).
