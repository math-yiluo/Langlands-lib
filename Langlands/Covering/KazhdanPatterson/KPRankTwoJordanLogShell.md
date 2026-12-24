# Logarithmic shells for Jordan cutoffs

This is an internal change of variables for the weighted idèle integrals in the Jordan orbital term. Write $I$ for the norm-one idèles, $v$ for the idèle absolute value, and $d(u)$ for the value in the adèles of $u\in I$. Let $e(s)$ be `splitIdele F s`.

`jordanLogChart` identifies $\mathbb R\times I$ with the idèles by $(s,u)\mapsto e(s)u$. The inverse takes $t$ to $(\log v(t),e(-\log v(t))t)$. The multiplicative type wrapper on the real coordinate expresses addition as the group law. Both maps are continuous, and their inverse identities use $\log v(e(s))=s$ and $v(u)=1$.

For any Haar measures $\mu$ on the idèles and $\nu$ on $I$, `exists_jordanIdeleMeasure_logIntegral` gives a positive scalar $c$ independent of the test and translate. For any $g$ integrable against $v(t)\,d\mu(t)$ and $a\in\mathbb R$ it gives

$$
\int g(t)v(t)\,d\mu(t)=c\int_{\mathbb R} v(e(s-a))\int_I g(e(s-a)u)\,d\nu(u)\,ds.
$$

Haar uniqueness gives the scalar on transporting Lebesgue measure times $\nu$ through the chart. Taking the weight into the integrand, applying Fubini and translating Lebesgue measure proves the formula.

Suppose $\chi$ is trivial on $e(\mathbb R)$. At fixed $k$ take the difference of two `jordanTwistedCutoff` functions with shifts $\beta(k),\gamma(k)$, assuming the difference is integrable. With $a=2r$ the two cutoff conditions become $\beta(k)\le s$ and $\gamma(k)\le s$. Hence `jordanLogShell` is the difference of these two indicators multiplied by

$$
v(e(s-2r))\int_I \chi(u) f(e(s-2r)d(u),k)\,d\nu(u).
$$

Here the factor $e(s-2r)$ in the argument of $f$ denotes its adèlic value. `exists_jordanLogShell_integral` expresses the original integral of the difference as $c$ times the integral of this shell over any closed bounded interval containing both shifts. Outside the interval the two indicators coincide, including when the shifts are equal.
