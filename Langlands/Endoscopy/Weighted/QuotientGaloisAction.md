# Galois action from the Levi quotient

Let \(C\) be a Levi quotient chart and let \(a\) be a quotient point over
\(L\) with a lift \(X\). The group \(\operatorname{Gal}(L/F)\) acts by
\(\rho\) on the ambient root datum and by \(\delta\) on the datum of the
chart. Assume `MatchesAction`, so the character map of \(\delta_\sigma\)
in ambient coordinates is \(r=v\rho_\sigma\) with \(v\in W_S\).

The lemma `correction_of_equivariant` uses the transport calculation
of `RationalQuotient` for a single element \(\sigma\). Put
\(Y(\chi)=\sigma(X(r^{-1}\chi))\). On linear functions, evaluation at
\(Y\) after transport by \(\delta_\sigma\) is evaluation at \(X\) followed
by \(\sigma\). This gives equality on the toral algebra. On invariants,
equivariance of \(a\) and inverse transport give \(C(Y)=a\). Since \(X\)
is ambient regular, its Levi root product is nonzero. The regular fibre
hypothesis then provides \(w\in W_S\) with \(wY=X\). Evaluating at
\(wr\chi\) gives the required correction
\[
  X(wv\rho_\sigma\chi)=\sigma(X(\chi)).
\]

Suppose now that \(a\) has elliptic monodromy over \(E\). Each lift is
regular by the twist condition. For separably closed \(L\), invertibility
of the ambient Weyl order gives the regular fibre hypothesis by
`regularFibres_of_unit`. If \(S\) is stable and \(a\) is equivariant,
`galoisAction` applies `ToralGaloisAction.ofCorrections` to obtain the
representation on the character lattice.

For a tower \(F\subseteq E\subseteq L\), suppose \(\rho\) is trivial
on \(\operatorname{Gal}(L/E)\). The theorem `elliptic_element` applies
`elliptic_of_twist` to the monodromy witness over \(E\), viewed over
\(F\). Its inverse acts on the lattice by an elliptic element of \(W_S\).
This conclusion holds for any `ToralGaloisAction` at the lift.
