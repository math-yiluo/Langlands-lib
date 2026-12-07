# Convergence of positive intertwining integrals over ℝ and ℂ

Let \(F\) be \(\mathbb R\) or \(\mathbb C\), \(d=[F:\mathbb R]\)
(`finrank ℝ F`), \(\mu\) an additive Haar measure on \(F\), and \(w\) a
permutation of \(\{0,\dots,m\}\). This module proves the convergence half
of the Gindikin–Karpelevich computation for \(\mathrm{GL}_{m+1}(F)\): the
positive intertwining integral of the spherical weight \(\varphi_e\) of
`Langlands.Representation.NormalizedIntertwining.Archimedean.IntertwiningSphericalWeight`
is finite at every point when
\[
e_i-e_j>d\,(j-i)\qquad\text{for all }i<j\text{ with }w(j)<w(i).
\]
The argument is the archimedean version of
`Langlands.Group.GL.PositiveIntertwiningSpherical`, reduced, as in Kazhdan
and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §I.2,
Proposition I.2.3 and its proof, pp. 62–63, to simple reflections; the rank one integral is
\(\int_F(1+\lVert c\rVert^2)^{(e_{k'}-e_k)/2}\,d\mu(c)\). With
\(e=d(\lambda+\rho)\) the condition reads
\(\lambda_i-\lambda_j>0\) on the inverted roots, since
\(\rho_i-\rho_j=j-i\). The module does not compute the value of the
integral.

## The integral

`positiveIntegral μ w Φ y`, for \(\Phi\colon\mathrm{GL}_{m+1}(F)\to[0,\infty]\), is
\[
I_w\Phi(y)=\int\Phi\bigl(w^{-1}\,n(X)\,y\bigr)\,dX ,
\]
where \(n(X)\) runs over the group \(U\cap wU^{-}w^{-1}\) of upper
unipotent matrices supported on the inversions of \(w\), in the
coordinates `inversionCoordinates w` of
`Langlands.Group.GL.InversionUnipotentHaar`, and \(dX\) is the product of
copies of \(\mu\) over `InversionRoot w`. The permutation matrix is
`permutation (m + 1) F w`.

- `continuous_positiveIntegral_integrand`, `positiveIntegral_const_mul`:
  for continuous \(\Phi\) the integrand is continuous and constants come
  out of the integral.
- `positiveIntegral_mul`: if
  \(\ell(w_1w_2)=\ell(w_1)+\ell(w_2)\) (`permutationInversionCount`), then
  \(I_{w_1w_2}\Phi=I_{w_1}(I_{w_2}\Phi)\) for continuous \(\Phi\). The
  proof is Tonelli's theorem with the measure preserving product map
  `inversionProduct_measurePreserving`.
- `inversionCoordinates_symm_one`, `positiveIntegral_one`: \(I_1\Phi=\Phi\).
- `inversionCoordinates_symm_simpleReflection`,
  `positiveIntegral_simpleReflection`: for the simple reflection
  \(s\) at \(k\), \(k'=k+1\), the integral is
  \(\int_F\Phi(s^{-1}(1+cE_{kk'})\,y)\,d\mu(c)\), with
  \(1+cE_{kk'}\) the matrix `PositiveSpherical.transvectionUnit`.

## Haar scaling

`abs_det_mulLeft`: multiplication by \(a\) on \(F\), as an
\(\mathbb R\)-linear map, has determinant of absolute value
\(\lVert a\rVert^d\). The proof uses that \(D(z)=\det(z\cdot)\) is
multiplicative, equals \(r^d\) on real \(r\), and satisfies
\(D(\bar z)=\overline{D(z)}\) through conjugation by the real linear map
\(z\mapsto\bar z\), so \(|D(z)|^2=D(\lVert z\rVert^2)=\lVert z\rVert^{2d}\).
`lintegral_comp_add_mul`: \(\int f(t+ac)\,d\mu(c)=\lVert a\rVert^{-d}\int f\,d\mu\)
for \(a\neq0\).

## Rank one factorization

With \(r=\sqrt{1+\lVert c\rVert^2}\) (`rankOneRadius`),
`permutation_inv_mul_transvectionUnit_val` factors
\[
s^{-1}(1+cE_{kk'})=\bigl(D_r+\bar c\,r^{-1}E_{kk'}\bigr)\,\kappa(c),
\]
where \(D_r\) is diagonal with \(r^{-1}\) at \(k\), \(r\) at \(k'\) and
\(1\) elsewhere (`rankOneDiagonal`, `rankOneUpper`), and \(\kappa(c)\)
(`rankOneUnitary`) is the identity outside the rows and columns
\(k,k'\), where it is \(r^{-1}\begin{pmatrix}-\bar c&1\\1&c\end{pmatrix}\).
`rankOneUpper_isUpperTriangular`, `rankOneUpper_apply_diag` and
`rankOneUnitary_mul_star` (\(\kappa\kappa^{*}=1\)) make this an Iwasawa
type factorization, so `sphericalWeight_permutation_inv_mul_transvectionUnit`
gives
\(\varphi_e(s^{-1}(1+cE_{kk'}))=(1+\lVert c\rVert^2)^{(e_{k'}-e_k)/2}\).

## Exponents and the simple reflection formula

`weylExponent F w e` is the exponent
\((w\cdot e)_t=e_{w(t)}+d\,(w(t)-t)\); `RootCondition F w e` is the
condition displayed above.

- `rootCondition_weylExponent_simpleReflection`: if \(w(k')<w(k)\), the
  root condition for \(w\) and \(e\) gives the root condition for
  \(ws\) and \(s\cdot e\), because \(s\) permutes the roots other than
  \((k,k')\) (`PositiveSpherical.lt_of_simpleReflection_lt`).
- `transvectionUnit_mul_diagonalUnits`:
  \((1+cE_{kk'})\operatorname{diag}(a)=\operatorname{diag}(a)(1+a_k^{-1}a_{k'}c\,E_{kk'})\);
  `permutation_inv_mul_diagonalUnits_mul`:
  \(w^{-1}\operatorname{diag}(a)\,w=\operatorname{diag}(a\circ w)\).
- `sphericalWeight_simpleReflection_iwasawa`: for \(u\) upper unipotent
  and \(\kappa\) unitary,
  \[
  \varphi_e\bigl(s^{-1}(1+cE_{kk'})\operatorname{diag}(a)\,u\,\kappa\bigr)
  =\prod_p\lVert a_{s(p)}\rVert^{e_p}\;
  \varphi_e\bigl(s^{-1}(1+(u_{kk'}+a_k^{-1}a_{k'}c)E_{kk'})\bigr).
  \]
  The proof moves \(\operatorname{diag}(a)\) to the left, using
  \((1+cE_{kk'})\operatorname{diag}(a)=\operatorname{diag}(a)(1+c'E_{kk'})\)
  with \(c'=a_k^{-1}a_{k'}c\) (`transvectionUnit_mul_diagonalUnits`).
  With \(t=u_{kk'}+c'\) it writes
  \((1+c'E_{kk'})\,u=v\,(1+tE_{kk'})\), where
  \(v=(1+c'E_{kk'})\,u\,(1+tE_{kk'})^{-1}\) is upper unipotent with
  \(v_{kk'}=0\) (`PositiveSpherical.transvection_conj_entry`), so that
  \(s^{-1}vs\) is upper unipotent
  (`PositiveSpherical.permutation_inv_conj_mem_upperUnipotent_of_entry`).
  Together with
  \(s^{-1}\operatorname{diag}(a)=\operatorname{diag}(a\circ s)\,s^{-1}\)
  this gives
  \[
  s^{-1}(1+cE_{kk'})\operatorname{diag}(a)\,u\,\kappa
  =\bigl(\operatorname{diag}(a\circ s)\,s^{-1}vs\bigr)\,
  s^{-1}(1+tE_{kk'})\,\kappa ,
  \]
  and the right \(K\)-invariance of \(\varphi_e\) removes \(\kappa\),
  while its covariance under the upper triangular factor on the left,
  whose diagonal is \(a\circ s\), gives the product
  \(\prod_p\lVert a_{s(p)}\rVert^{e_p}\).
- `prod_norm_rpow_weylExponent_simpleReflection` combines
  \(\prod_p\lVert a_{s(p)}\rVert^{e_p}\) with the Jacobian
  \(\lVert a_k^{-1}a_{k'}\rVert^{-d}\) into
  \(\prod_p\lVert a_p\rVert^{(s\cdot e)_p}\).
- `positiveIntegral_simpleReflection_spherical`:
  \[
  I_s\varphi_e=\Bigl(\int_F(1+\lVert c\rVert^2)^{(e_{k'}-e_k)/2}\,d\mu(c)\Bigr)\,\varphi_{s\cdot e},
  \]
  by the three previous items and `lintegral_comp_add_mul`.
- `lintegral_rankOne_lt_top`: the constant is finite when
  \(e_k-e_{k'}>d\), by Mathlib's `integrable_rpow_neg_one_add_norm_sq`
  (\(\dim_{\mathbb R}F=d\)).

## Convergence

`positiveIntegral_spherical_lt_top`: under `RootCondition F w e`,
\(I_w\varphi_e(y)<\infty\) for every \(y\). The proof is by strong
induction on \(\ell(w)\). For \(w=1\) the integral is \(\varphi_e(y)\).
Otherwise `PositiveSpherical.exists_descent` gives \(k\) with
\(w(k')<w(k)\); then \(w=(ws)s\) with \(\ell(w)=\ell(ws)+1\), so
\[
I_w\varphi_e=I_{ws}(I_s\varphi_e)=C_{e,k}\,I_{ws}\varphi_{s\cdot e},
\]
where \(C_{e,k}<\infty\) because the root condition at the inversion
\((k,k')\) of \(w\) is \(e_k-e_{k'}>d\), and
\(I_{ws}\varphi_{s\cdot e}(y)<\infty\) by induction, since the root
condition passes to \(ws\) and \(s\cdot e\).
