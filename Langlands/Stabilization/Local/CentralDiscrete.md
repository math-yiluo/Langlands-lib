# The lifted centre on the normalized discrete trace

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.5.1, p. 1206, define the twist of the discrete representation
and the external Fourier phase of its height coefficient. X.7.2, p. 1230,
uses inversion in this variable. `CentralDiscrete.Statement` gives the
translation identity for the ordinary discrete contribution to that argument.

Let \(P\) be an `AdelicDiscreteModel`, \(z\) the canonical lift of \(X\)
and \(h(a)=r f(az)\) for adelic tests \(h,f\) and \(r\in\mathbb C\).
The twist fixes \(z\), and \(z\) acts trivially on the canonical quotient
representation and on every proper induced representation in the model.
For every level and pair of spectral labels, write \(T_f(p)\) for
`P.value` and \(I_f(Y)\) for `P.atHeight`, suppressing the labels.
With \(\mathbf e(t)=\exp(2\pi i t)\), the identities are

\[
 T_h(p)=r\,\mathbf e(\langle X,p\rangle)T_f(p),\qquad
 I_h(Y)=r I_f(Y+X).
\]

These equalities use the model's definitions of diagonal sums and integrals.
They make no assertion of trace class or convergence at general frequency.
For a semi-finite expansion realized by \(P\) at frequency zero, the
trace on \(h\) is \(r\) times the trace on \(f\) at each pair of labels
above the ramified set, at each infinitesimal character and in total.
The latter two identities hold on all adelic tests by enlargement of the
finite set of places. The statement concerns the ordinary side of the
comparison and does not assume a central character on its constituents.
