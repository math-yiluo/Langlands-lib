# Fixed coefficients and the sign at a central point

Let \(L=K(\sqrt d)\) be a quadratic field extension of a number field,
\(r_i\) a nonempty finite family of distinct real places where \(d\) stays
nonsquare, and \(\xi\) a Hecke character of \(L\). Write \(C\) for
`quadraticComplement` and \(\xi_i\) for `quadraticReal`. Given a map
\(\pi:H\to J\) from a finite index set, lifts \(x_k\in L^\times\), and
fixed finitely supported complex coefficients \(c_k\) on the finite rows,
`quadraticTotals` is
\[
 M_x(w,j)=\sum_{\pi(k)=j} c_k(w)/C(x_k).
\]

## Independent changes of lifts

Choose any finite set \(T\) of finite places of \(K\) and any neighbourhood
\(U\) of the tuple of ones in the product of the corresponding completions.
Allow each \(x_k\) to be multiplied independently by \(b_k\in K^\times\)
whose finite tuple lies in \(U\). `quadraticTotals_fixed_iff` says that
all these changes preserve \(M_x\) precisely when \(c=0\) or all \(\xi_i\)
are trivial on real scalars. In particular the criterion applies with
unrestricted scalar changes.

For the necessity, choose a nonzero \(c_k(w)\) and change only \(x_k\).
Subtract the two sums at \(\pi(k)\) and cancel this coefficient. By
multiplicativity \(C(b_k)=1\) on the given neighbourhood constraint,
so `quadraticComplement_window_iff` applies. The reverse direction follows
by multiplication. Repeated values of \(\pi\) cause no ambiguity in this
argument.

Suppose that the projected real Hilbert images of the \(x_k\) are
\(z_{\pi(k)}\). Given local continuous characters \(\eta_i\) with
\(\xi_i(y)=\eta_i(y/\bar y)\), `quadraticTotals_of_descent` gives
\[
 M_x(w,j)=\left(\sum_{\pi(k)=j} c_k(w)\right)
             \prod_i\eta_i(z_{j,i}).
\]
Indeed `quadraticComplement_of_descent` gives the same multiplier for
each term over \(j\). If each \(z_{j,i}\) has vanishing imaginary coordinate,
`central_product_sq` shows that this multiplier squares to one by
`Cone.inv_central`. Local factorization is characterized by
`quadraticReal_descent_iff`.

## Orbital interpolation

Take finite \(J\), distinct central tuples \(z_j\) as above, cone measures
\(A\), an open finite test window \(W\), and a choice \(X\) of global
quadratic units whose real Hilbert images are the sample points. Assume
the prescribed projections for \(x_k\), non-norm representatives \(u_i\),
Borel structures and Haar measures \(\mu_i\) on the real groups, measurable
tori with measures \(dt_i\), and `CompatibleOrbits` for all the regular
measures \(\nu\). Take the parameters \(a,t,s\) of the real comparison,
`IsChi` for each \(\chi_i\), and
\(\operatorname{rootParameter}(\chi_i)(y)\theta_i(y/\bar y)=1\) for every
local quadratic unit \(y\).

`quadratic_auxiliary_iff` allows any nonzero rescaling \(Q\) of the
regular rows. Auxiliary interpolation for these samples is equivalent to
the following identity for every finite row \(w\),
\[
 (p_{j,e}(w))_{j,e}
   =\operatorname{weights}\bigl(h_z,A,
      \operatorname{factors}(\mu,dt,\operatorname{realLambda}\circ a,t),
      M_x(w,\cdot)\bigr).
\]
The proof applies `finite_auxiliary_iff`, `principal_weight` and
`quadratic_product`.

With each \(dt_i\) Haar, `fixed_quadratic_iff` asks for this interpolation
for every allowed scalar change of the target lifts, with \(p,c,X\) fixed
and \(Q\) free to vary. It is equivalent to the displayed identity at the
original lifts together with the condition \(c=0\) or triviality of every
\(\xi_i\) on scalars. Indeed the unmodified lifts are allowed, the local
factors are nonzero, and `weights_injective` forces equality of the totals.
Conversely the identity and invariant totals give interpolation with
\(Q=1\) throughout.
