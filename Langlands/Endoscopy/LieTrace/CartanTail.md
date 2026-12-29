# Logarithmic integrals near the singular set of a Cartan

Let \(G\) be a connected reductive group over a nonarchimedean local field \(F\)
of characteristic zero and let \(\mathfrak t\) be the Lie centralizer of a
regular point \(y\). Write \(D(z)\) for the residue-normalized absolute value
of `lieDiscriminant F z.val`. For \(R\ge 0\), `logTail m R` is the function
\((1+|\log x|)^m\) on \(0<x\le e^{-R}\), extended by zero elsewhere.

`CartanTailStatement` asserts that there is an \(\varepsilon>0\) such that
for every additive Haar measure \(dZ\) on \(\mathfrak t\), compact
\(K\subseteq\mathfrak t\), and integer \(m\ge 0\), there is a constant
\(B\ge 0\) for which the weight is integrable on \(K\) and
\[
 \int_K \mathrm{logTail}(m,R,D(z))\,dZ \le B e^{-\varepsilon R}
 \qquad (R\ge 0).
\]
The rate is independent of the measure, compact set and power.

This is the Lie algebra estimate corresponding to the analytic step in
Arthur, *A local trace formula* (1991), Lemma 4.3, pp. 31–32. On the indicated
locus \(R\le |\log D(z)|\), so this form also controls powers of
\(R+|\log D(z)|\) up to a factor depending on the degree. The statement
concerns the discriminant weight alone.
