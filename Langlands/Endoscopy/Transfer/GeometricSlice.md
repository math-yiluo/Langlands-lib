# Geometric transporters between twisted semisimple slices

`Descent.GeometricSliceStatement` concerns a connected reductive group
\(G\) over a nonarchimedean local field \(F\) of characteristic zero and
an automorphism \(\theta\) of finite geometric outer order. Write
\(x^g=g^{-1}x\theta(g)\), and let \(C_p\) be the full rational stabilizer
of \(p\) for this action. Suppose \(p\) is twisted semisimple and
\(q\in G(F)\) is geometrically twisted conjugate to \(p\).

There is an open neighborhood \(U\) of \(1\) in \(G(F)\) with the
following property. Let \(z\in C_p\) and \(w\in C_q\) have ordinary
conjugates in \(U\) under \(C_p\) and \(C_q\), respectively. Then for
every \(g\in G(\overline F)\),
\[
                 (zp)^g=wq \quad\Longrightarrow\quad p^g=q .
\]
In particular, taking \(q=p\) controls all geometric conjugators on one
slice. There is no assertion that those conjugators lie in the identity
component.

This internal criterion is for the comparison of geometric classes in
semisimple descent. The rational transporter assertion in
[`FixedSliceStatement`](FixedSlice.md) motivates the question for one
slice. To see the role of two slices, choose \(a\) with \(p^a=q\).
After moving both perturbations to small representatives, replace
\(w\) by \(awa^{-1}\) and \(g\) by \(ga^{-1}\). Both perturbations
are now fixed by \(\sigma=\operatorname{Int}(p)\theta\).
For a transporter \(h\) between the resulting points, iteration gives
\(\sigma^i(h)=z^{-i}h(awa^{-1})^i\). The weight ratios used in
[`TwistRecurrenceProof`](../Weighted/TwistRecurrenceProof.md) give a
separable recurrence in a faithful matrix representation over the
algebraic closure. The associated linear operator on matrices tends
to the identity as the perturbations tend to \(1\). Removing the simple
root \(1\) leaves a polynomial invertible on operators near the identity,
which forces \(\sigma(h)=h\).
