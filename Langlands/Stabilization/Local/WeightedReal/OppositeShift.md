# Shifting the opposite integral at an evaluation point

`OppositeShiftStatement` uses the nilradical determinant coefficient $\phi$
of `NilradicalCoefficientSpace`. For a basis $n_i$ of the nilradical it is
the determinant of the matrix $B(\operatorname{Ad}(x)n_i,n_j^\dagger)$
for the trace form $B$. In particular $\phi(1)\ne0$. For $g\in G$ and
$j\in\mathbb N$ set
\[
 c_{j,g}(k)=\left(\frac{\phi(g^{-1}k)}{\phi(1)}\right)^{2j},\qquad
 D_j=\{\nu:\nu+4j\rho_P\text{ lies in the open positive chamber}\}.
\]
The coefficient takes the value $\phi(1)$ on the opposite radical. The
continuous multiplier $c_{j,g}$ on $K$ is right $K\cap M$-invariant.
It preserves compact covariance and compact finiteness for normalized
induction from the zero Levi. For such a compact section $f$, the normalized
extensions satisfy
\[
 F_{\nu,c_{j,g} f}(g\bar n)= F_{\nu+4j\rho_P,f}(g\bar n)
\]
for every $\nu$ and $\bar n$. Consequently on an inner-type group with
irreducible tempered inducing data the opposite integral on the left, tested
against any compact-finite inducing vector, converges absolutely and is
holomorphic on $D_j$ for any fixed Haar measure on the opposite radical.
The multiplier depends on $g$. The assertion gives no continuation for
an arbitrary unmultiplied input at $\nu$ outside the open chamber.

If $\rho_P$ is positive on the trace duals of positive roots, each parameter
belongs to $D_j$ for all sufficiently large $j$. This includes minimal $P$
by `rho_pos_of_isTraceDual`.

This is a derived identity for the open-chamber intertwining integrals
of Arthur, *On the Fourier transforms of weighted orbital integrals*, §2,
pp. 171–172. It combines the multiplication construction in `InductionMultiplication`
and `MinimalPrincipalSeriesShiftProof` with the Cartan involution, which
exchanges the two radicals. The exponent $4j\rho_P$ comes from taking
the $2j$-th power of the determinant on the nilradical.
