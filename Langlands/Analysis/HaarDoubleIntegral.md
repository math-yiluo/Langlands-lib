# Decay of double Haar integrals

`haarDoubleIntegral μ C f a` is the integral of \(f(xau^{-1})\) over
\((u,x)\in C\times C\) for a two-sided Haar measure. For compact \(C\) and
integrable real \(f\), `haarDoubleIntegral_eq` writes it as
\[
 \int_H \mu(S(C,a,z)) f(z)\,d\mu(z),\qquad
 S(C,a,z)=\{u\in C:zua^{-1}\in C\}.
\]
Right invariance makes the change of variables \(z=xau^{-1}\) possible.
Fubini applies because the integrand with the indicator of the slice is
dominated by \(|f(z)|\) on \(C\times H\).

`tendsto_haarDoubleIntegral_of_overlap` derives a decay criterion from this
identity. Suppose nonnegative weights \(w_t\) tend to infinity along a
countably generated filter and for every compact \(C\) the products
\(w_t\mu(S(C,a_t,z))\) are bounded uniformly in \(t,z\). Then for fixed
\(k,l\in H\) and compact \(C\) of positive measure, the double integral at
\(k a_t l\) times \(w_t\) tends to zero.

Indeed, the hypothesis passes to \(k a_t l\) by replacing \(u\) by \(ul^{-1}\)
and enlarging the compact set to \(Cl^{-1}\cup Ck\). For a fixed \(z\), a
nonempty slice for \(b=k a_t l\) forces \(b\in D=C^{-1}zC\). In that case the
slice for \(E=C\cup zCD^{-1}\) contains all of \(C\). The bound for \(E\)
would therefore bound \(w_t\mu(C)\). This proves eventual emptiness at each
\(z\). Dominated convergence now applies with a constant multiple of \(|f|\).
