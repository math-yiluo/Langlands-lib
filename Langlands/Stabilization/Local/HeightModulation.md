# Height characters on compact adelic tests

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.5.1, p. 1206, describe tensoring the discrete representations
by a character of the height space. X.7.2, p. 1230, integrates the resulting
traces. `HeightModulation.Statement` realizes this twist on the test side
and identifies the sums at each fixed frequency.

For a normalized adelic discrete model \(P\), level system \(K\) and
adelic test \(f\), there is a family of adelic tests
\[
 g_p(a)=\exp(-2\pi i\langle H(a),p\rangle)f(a)
\]
with \(g_0=f\). Whenever \(f\) has the omitted unit off a finite set
\(V\), all the \(g_p\) have the same omitted unit. Applying the normalized
test operation at \(q\) to \(g_p\) gives the normalized test at \(p+q\)
on \(f\), with a single determinant factor. The corresponding `value`
at every pair of labels satisfies the same shift law.

For the order of summation we use X.5.3, pp. 1207–1208, in particular
(v) and the paragraph following it on p. 1208. Suppose `P.Realizes`
identifies the frequency-zero operators with a
semi-finite expansion \(d\). For every \(V\) containing the ramified set
and every frequency \(p\), the selected main and proper components at
\(p\) are trace class, and the weighted trace is the trace of the
\((\nu,c^V)\) part of \(d\) on \(g_p\). With the omitted unit, only
finitely many outside characters contribute for each \(\nu\). Their
sum equals the trace at \(\nu\), and these sums converge absolutely
over \(\nu\) to the full trace on \(g_p\). This is pointwise in \(p\).
An integrable bound in \(p\) is a separate requirement.
