# The standard genuine intertwiner on the spherical line

`KPSphericalIntertwinerStatement` gives Kazhdan–Patterson Proposition I.2.4.
Let \(F\) be nonarchimedean local with a primitive \(n\)-th root of unity,
\(r,n\geq 1\), and \(|n|_F=1\) for the residue-normalized absolute value.
Use the arithmetic Hilbert symbol \(H\) or its inverse consistently with the
choice of convention. The actual parameter-\(c\) cover is formed with
`steinbergKPCocycle` from the central Steinberg kernel and its homomorphism to
\(\mu_n(F)\) with root defects \(H(x,y)^{-1}\). The exponent condition on
the coefficients follows from membership in the roots of unity. The supplied
diagonal formula is that of `steinbergKPCocycle_diagonal` with the Hilbert-symbol
interchange law. The equivalent `kpPullbackCocycle` uses the corresponding
pushout and determinant correction.

## Spherical data

Take local splitting data for the projection on the full integral subgroup
with the three restrictions of Proposition 0.1.3. Write \(K^*\) for its
compact open lifted subgroup. Let \(P\) be the canonical tame inducing datum
of §I.1, with continuous genuine character and a central restriction that
is unramified and normalized. These conditions are the ones in
`KPUnramifiedPrincipalSeriesStatement`. The lift \(g\) of the permutation
matrix of \(w\) belongs to \(K^*\), so it is the source's normalized lift.
Write \(Q\) for the Weyl transport of \(P\) by \(g\).

Use a field unit \(\pi\) of valuation order one and set
\(\chi_\alpha=\omega_\alpha^n\) for the root pullbacks of the central
restriction of \(P\). Assume \(|\chi_\alpha(\pi)|_{\mathbb C}<1\) for each
positive root inverted by \(w\). This is the convergence condition in
Proposition I.2.3(b). For an additive Haar measure \(\mu_F\) on \(F\), put
\(m=\mu_F(\mathcal O_F)\) and take the Haar measure on the lifted inversion
subgroup with integral-subgroup mass \(m^{\ell(w)}\).

## Action on the normalized vector

The proposition records that \(Q\) is canonical and that the \(K^*\)-fixed
subspaces of the two principal series each contain a unique vector whose
scalar value at the identity is one. Denote these by \(v_0(P)\) and
\(v_0(Q)\). For a map \(I_w\) satisfying `HasKPIntertwiningIntegral` with
that measure and lift, it requires
\[
 I_w v_0(P)=
 \left(\prod_{\alpha>0,\,w\alpha<0} m\,
       \frac{E(|\cdot|_F\chi_\alpha)}{E(\chi_\alpha)}\right)v_0(Q).
\]
Here \(E(\chi)\) is `kpInverseTateFactor`, the reciprocal of the source's
\(L(\chi)\). The denominator is nonzero in the convergence chamber. The
vector equality is on the actual smooth representation for \(Q\).

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984). See Proposition I.2.4, p. 63 (PDF p. 30), and its proof on
pp. 63–65 (PDF pp. 30–32). See §I.2, p. 62 (PDF p. 29), for the root
characters and Euler factors and p. 63 (PDF p. 30) for the convergence
criterion. The canonical extension and vectors are on pp. 59–60 (PDF pp.
26–27), and the cover and integral splitting on pp. 38–44 (PDF pp. 5–11).
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
