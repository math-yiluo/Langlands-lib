# Recovering the action from a free orbit

`Langlands.Ngo.Local.arithmeticMonodromy` proves
[`ArithmeticMonodromyStatement`](ArithmeticMonodromy.md). The proof
uses the free orbit construction in Ngô, §3.7.3, with simultaneous
action on the coefficients and the root datum.

For each \(\gamma\), form a new point \(y\) from \(x\). Precompose
by the coefficient and toral transformations for \(\gamma^{-1}\)
and postcompose by \(\sigma_\gamma\). Compatibility on power series,
applied to constants, gives \(K\)-linearity in the sense of algebra
maps. On invariant functions the equivariance of \(a\) cancels the
two transformations. Thus \(y\) lies over the same arc. On linear
functions the formula is
\[
 y(\ell_{\delta_\gamma m})=\sigma_\gamma(x(\ell_m)).
\]

There is a unique \(w\in W\) with \(y=x\circ w\). Set
\(A_\gamma=w\delta_\gamma\). Any other datum automorphism \(B\)
with the same formula in the prescribed coset would give another
Weyl translate by \(B\delta_\gamma^{-1}\). Equality on all linear
functions suffices by `toralAlgHom_ext`. Freeness therefore proves
uniqueness for each \(\gamma\).

Automorphisms of the root datum normalize the Weyl group. Hence
products lie in the prescribed cosets, and their action on linear
functions gives the product formula by uniqueness. The same argument
at the identity and at each inertia element gives the unit law and
the restriction to geometric monodromy. For a change of point by \(w\),
apply uniqueness to \(wBw^{-1}\). The converse follows by evaluating
at \(wm\).

To prove local constancy, first keep the twist fixed near \(\gamma\).
For each of the finitely many Weyl translates of that twist other
than \(A_\gamma\), some character violates the evaluation formula
at \(\gamma\). Local constancy of its coordinate orbit excludes the
same translate throughout a neighbourhood. Intersect these finitely
many neighbourhoods to obtain constancy of \(A\).
