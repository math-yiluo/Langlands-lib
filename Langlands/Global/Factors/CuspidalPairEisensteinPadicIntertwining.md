# The finite-place block-swap integral as a Shahidi intertwining integral

Let \(m=r+1\), \(n=t+1\) and \(N=m+n\), and fix a finite place \(v\) of a
number field \(F\). Let \(D\) and \(D^\vee\) be spectral presentations of
\(T\) and `dualRealization T'`, with local representations \(\pi_v\) and
\(\pi'_v\). The function \(\phi\) satisfies `IsSection T T'` and its
normalized compact Levi slices lie in the product span of the two finite
slices. Write \(\Phi=\operatorname{twisted}(\phi,s)\) and let
\(\iota_v\) denote `blockAt` with the rank reindexing.

The theorem `padicBlockSwapIntertwining` proves
`PadicBlockSwapIntertwiningStatement`. It assumes the two local
representations are irreducible and admissible and assumes
`ShahidiIntertwiningConvergenceStatement` for the canonical p-adic data
at \(v\). Fix any additive Haar measure \(\mu\) on the local rectangular
matrix space with its completion Borel structure. The theorem gives a
real \(a\) such that, for \(\operatorname{Re}(s)>a\), every adelic \(g\)
and every rectangular adelic base matrix \(Z\) with integrable fiber have
a finite family \(f_i\) in the convergence domain of \(A_\mu(s)\) and
complex-linear forms \(\Lambda_i\) on the local pair tensor.

To specify the two identities for that family, let \(g'_v\) be the
component of \(u'(Z)g\) at \(v\) in local rank coordinates. Let \(h\) have
the components of \(Wu'(Z)g\) away from \(v\) and component \(1\) at \(v\).
With \(c(s,y)=|\det y|_v^{s(n-m)/(2N)}\), the pointwise expansion is
\[
  \Phi(\iota_v(y)h)=c(s,y)\sum_i\Lambda_i(f_i(y))
  \qquad (y\in\mathrm{GL}_{N}(F_v)).
\]
If \(\mu_v\) is the adelic fiber measure giving integral matrices volume
one and \(\mu_v=\rho\mu\), the one-place integral is
\[
  \int \Phi(Wu'(\operatorname{localMatrix}(v,x)+Z)g)\,d\mu_v(x)
  =
  c(s,g'_v)\rho
  \sum_i \Lambda_i\bigl(\operatorname{pairFlip}^{-1}
                       ((A_\mu(s)f_i)(g'_v))\bigr).
\]
Here \(A_\mu(s)\) is `shahidiIntertwining` with the indicated Haar
measure, and `pairFlip.symm` identifies the swapped target tensor
with the source tensor.

The proof first applies the convergence statement with the product of
the normalized additive Haar measure on \(F_v\). Haar uniqueness
expresses \(\mu\) as a positive multiple of that product. Each smooth
scalar test integral and its representing vector scale by the same
constant, which gives the full source domain on the same half-plane.
The theorem `exists_padic_local_sections` then supplies the displayed
pointwise expansion with \(h\) fixed. The fiber identity substitutes
\(w_{m,n}u'(x)g'_v\) for \(y\). The Weyl factor and the unipotent both
have determinant norm one, so the determinant character is constant
along the fiber. Its nonzero value and the positive measure ratio
transfer integrability of the fiber to integrability of the finite
sum of coefficients with respect to \(\mu\). The finite-sum evaluation
theorem evaluates that integral using the same sections and forms.

The local operator and its domain come from Shahidi, *Fourier transforms
of intertwining operators and Plancherel measures for GL(n)* (1984),
(0.1), p. 72. The identity gives the finite-place term in the setting
of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)* (1989), §II.1
and Lemma III.1. [Shahidi (1984)](https://www.jstor.org/stable/2374430),
[Mœglin–Waldspurger §II.1](https://numdam.org/item/10.24033/asens.1595.pdf#page=40),
[Lemma III.1](https://numdam.org/item/10.24033/asens.1595.pdf#page=47).
