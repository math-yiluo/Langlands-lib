# Proof of length-additive composition of the standard genuine intertwining integrals

This module proves `KPIntertwiningCompositionStatement` (module
`Langlands.Covering.KazhdanPatterson.KPIntertwiningCompositionStatement`)
as the theorem `kpIntertwiningComposition`. This is Kazhdan and Patterson
(*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), Proposition I.2.3(a),
pp. 62–64, PDF pp. 29–31) for the standard intertwining integrals
\[
(I_gf)(x)=\int_{\widetilde U_g}f(g^{-1}a\,x)\,da
\]
of genuine principal series of a degree-\(n\) cover \(\widetilde G\) of
\(\mathrm{GL}_r(F)\), where \(g\) lifts the permutation matrix of
\(w\) and \(\widetilde U_g=\widetilde U\cap g\widetilde U^-g^{-1}\).
Let \(w_1w_2\) be length additive, \(g_1,g_2\) lifts, \(P\) the inducing
datum and \(Q\) its twist by \(g_2\). Let \(I_2\) and \(I_1\) be
intertwiners for \(P\to Q\) and \(Q\to Q^{g_1}\) whose scalar values are
given by absolutely convergent integrals for the Haar measures
normalized by \(\mu_F(\mathcal O_F)^{\ell(w_i)}\) on integral points.
Then \(I_1\circ I_2\), transported to the target \(P^{g_1g_2}\), has
scalar values given by the absolutely convergent integral for
\(g_1g_2\) and the normalized measure for \(w_1w_2\).

On printed p. 63 Kazhdan and Patterson call Proposition I.2.3(a) a
simple application of Fubini's theorem. They then use the composition
formula, by induction on the length, to reduce the convergence assertion
I.2.3(b) and the spherical computation of Proposition I.2.4 to simple
reflections. The Lean proof makes the Fubini step precise: before
exchanging the order of integration it proves that the composite
integrand is jointly absolutely integrable. For this it uses positive
integrals on the linear group \(\mathrm{GL}_r(F)\): the positive
majorant and minorant of the module
`Langlands.Covering.KazhdanPatterson.KPScalarValueBounds` and the
positive Gindikin–Karpelevich identity of the module
`Langlands.Group.GL.PositiveIntertwiningSpherical`. It computes no
rank-one integral on the cover.

## Transport of the target

`scalarValue_eqRec_comp`: transporting \(I_1\) along the equality
\((P^{g_2})^{g_1}=P^{g_1g_2}\) (`KPPrincipalSeriesCharacter.weylTwist_mul`)
does not change the scalar values of \(I_1\circ I_2\). The proof is
`subst`.

## Size zero

For \(r=0\) the lifted intertwining subgroup is trivial
(`eq_one_of_kpIntertwiningSubgroup_zero`): its elements are values of
the unipotent splitting on the trivial group. So every normalized
measure is the point mass of weight \(\mu_F(\mathcal O_F)^{\ell(w)}\) at
the identity, and each integral is that weight times the value at the
identity (`integral_kpIntertwining_zero`). `hasKPIntertwiningIntegral_comp_zero`
multiplies the weights using \(\ell(w_1w_2)=\ell(w_1)+\ell(w_2)\).

## Positive size

Let \(r=m+1\). By `eq_kpInversionMeasure` (module
`Langlands.Covering.KazhdanPatterson.KPIntertwiningCoordinates`) the
three normalized measures are the coordinate measures
`kpInversionMeasure`, the images of the product measures
\(\mu_F^{\mathrm{Inv}(w)}\) under the inverse coordinates
`kpInversionLift`. Integrals over \(\widetilde U_g\) are therefore
integrals over \(F^{\mathrm{Inv}(w)}\)
(`integral_kpInversionMeasure`, `integrable_kpInversionMeasure_iff`).
Fix a uniformizer \(\pi\) (order one) and write \(\chi_P\) for the
exponent character of \(P\), \(\Psi_\chi\) for the positive spherical
function, and \(I_w\Phi(y)=\int_{U_w}\Phi(w^{-1}ay)\,da\) for the
positive intertwining integral `intertwining μF w Φ` on
\(\mathrm{GL}_r(F)\) (module
`Langlands.Group.GL.PositiveIntertwiningIntegral`).

- `intertwining_projection`: \(I_w\Phi(q(y))\) is the lower integral
  of \(\Phi(q(g^{-1}\,\mathrm{lift}(X)\,y))\) over the coordinates
  \(X\).
- `intertwining_spherical_lt_top_of_hasIntegral`: if a standard
  intertwiner for \(g\) has absolutely convergent scalar integrals, then
  \(I_w\Psi_{\chi_P}(q(y))<\infty\) for every \(y\). Take \(f_0\) and
  \(y_0\) with \(S_{f_0}(y_0)\ne0\) (`exists_scalarValue_ne_zero`). The
  minorant `exists_spherical_le_sum` bounds \(\Psi_{\chi_P}\circ q\) by
  \(M\sum_{c\in s}|S_{f_0}(\,\cdot\,c)|\), and each
  \(\int|S_{f_0}(g^{-1}a\,yc)|\,da\) is finite by hypothesis.

`hasKPIntertwiningIntegral_comp_succ` then argues as follows, for a
vector \(f\) and a point \(x\).

1. **Finiteness of the constants.** Applied to \(I_2\) at \(y=1\), the
   previous lemma gives \(I_{w_2}\Psi_{\chi_P}(1)<\infty\). Applied to
   \(I_1\) and \(Q\), it gives
   \(I_{w_1}\Psi_{\chi_Q}(q(x))<\infty\).
2. **The inner bound.** By the majorant `exists_enorm_scalarValue_le`
   and the Gindikin–Karpelevich form `intertwining_spherical`
   \(I_{w_2}\Psi_\chi(y)=I_{w_2}\Psi_\chi(1)\,\Psi_{w_2\cdot\chi}(y)\),
   \[
   \int|S_f(g_2^{-1}a_2\,y)|\,da_2\le M\,I_{w_2}\Psi_{\chi_P}(1)\,
   \Psi_{\chi_Q}(q(y)),
   \]
   because \(\chi_Q=w_2\cdot\chi_P\) (`exponentCharacter_weylTwist`).
3. **Tonelli.** With
   \(\Phi(X_2,X_1)=S_f\bigl(g_2^{-1}\,\mathrm{lift}(X_2)\,g_1^{-1}\,
   \mathrm{lift}(X_1)\,x\bigr)\), the inner bound and step 1 give
   \(\int|\Phi|<\infty\) for the product measure, so \(\Phi\) is
   integrable on \(F^{\mathrm{Inv}(w_2)}\times F^{\mathrm{Inv}(w_1)}\).
4. **Change of variables.** The coordinate form of
   \((a_2,a_1)\mapsto w_1a_2w_1^{-1}a_1\) is measure preserving onto
   \(F^{\mathrm{Inv}(w_1w_2)}\) (`inversionProduct_measurePreserving`,
   module `Langlands.Group.GL.InversionUnipotentHaar`). On the cover
   \(g_1\,\mathrm{lift}(X_2)\,g_1^{-1}\,\mathrm{lift}(X_1)\) is the lift
   of the product (`kpInversionLift_mul`), so \(\Phi\) is the integrand
   for \(g_1g_2\) composed with this map. Hence that integrand is
   integrable, and its integral equals \(\int\Phi\).
5. **Fubini.** The scalar value of \(I_1(I_2f)\) at \(x\) is the
   iterated integral of \(\Phi\), by the two hypotheses. By
   `integral_prod_symm` it equals \(\int\Phi\), which is the integral
   for \(g_1g_2\) by step 4.

`kpIntertwiningComposition` splits on \(r\) and applies the two cases.
