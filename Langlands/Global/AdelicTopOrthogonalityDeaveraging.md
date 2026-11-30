# Removing the compact average from square-integrable orthogonality at the full parabolic

Let \(F\) be a number field and \(G\) a group scheme over \(F\) whose structure morphism is affine and locally of finite type and whose total space is affine. Let `fam` be a standard parabolic family of \(G\); it carries the connected reductivity of \(G\). Write \(P_G\) for the parabolic of the top index `fam.top` and \(M_G\) for its Levi, \(G(\mathbb A)^1\) for the norm-one subgroup `normOneSubgroup F G`, \(\Gamma\) for its subgroup `rationalNormOneSubgroup F G` of rational points, and \([G]^1\) for the quotient `NormOneRationalQuotient F G` with its measure `normOneRationalQuotientHaarMeasure F G`. For a point \(q\) of \([G]^1\), \(\dot q\) is its representative `Quotient.out q` in \(G(\mathbb A)^1\).

The module has one statement, `TopOrthogonalityDeaveragingStatement`, and its proof, `topOrthogonalityDeaveraging`.

## The statement

`TopOrthogonalityDeaveragingStatement` says the following. Let

1. \(K\) be a subgroup of the adelic points of \(G\) with `IsIwasawaCompact (fam.p fam.top) K`: \(K\) is compact and the image of the adelic points of \(P_G\) times \(K\) is the whole group;
2. `rho` be a matrix representation of \(G\), `hsmooth` the smoothness of \(G\) of some relative dimension and `hcalc` adelic differential commutator data for \(G\) (no closed embedding is assumed);
3. \(u\) be a function on the adelic points of \(G\) that is left invariant under the rational points (`IsLeftInvariantUnder F G (rationalSubgroup F G) u`);
4. \(u\) satisfy `IsSquareIntegrableOrthogonal K rho hsmooth hcalc fam.top u`, with the compactness of \(K\) taken from hypothesis 1: for every square-integrable inducing form \(\varphi\) of \(P_G\) and every \(x\) in the positive split component of `fam.top`, the function \((k,m)\mapsto\varphi(x\,\dot m\,k)\,\overline{u(x\,\dot m\,k)}\) on \(K\) times the norm-one rational quotient of \(M_G\) is integrable for the product of the Haar probability measure of \(K\) and the quotient measure, with integral zero.

Then for every square-integrable inducing form \(\psi\) of \(P_G\) (`IsSquareIntegrableInducedForm` for \(K\), `rho`, `hsmooth`, `hcalc` and the data of `fam.top`) and every \(z\) in the positive split centre `RestrictionSplitCentre.canonicalSubgroup F G` of \(G\), the function

\[
  q\ \longmapsto\ \psi(\dot q)\,\overline{u(z\,\dot q)}
\]

on \([G]^1\) is integrable, and its integral is zero.

The square-integrable form is the unconjugated factor, as in `IsSquareIntegrableOrthogonal`. The integrand is evaluated at the chosen representative \(\dot q\); since \(\psi\) and \(u\) are both left invariant under the rational points and \(z\) is central, it does not depend on that choice. When `fam` is the intrinsic standard family of a Levi \(M_Q\), the conclusion is the condition `IsLeviNormOneOrthogonal` of the module `AdelicLeviSliceSquareIntegrableOrthogonality`.

## Proof

**Invariance of \(\psi\).** By `topInducingInvariance`, \(\psi\) is left invariant under the rational points and under the positive split centre of \(G\).

**The split point.** The composite \(M_G\to P_G\to G\) is an isomorphism (`isIso_topLevi`); call it \(e\). The point \(y=e^{-1}(z)\) lies in the positive split centre of \(M_G\) (`map_mem_canonicalSubgroup`), which is the image of the positive real points of the split component of `fam.top` (`imageSubgroup_eq_canonicalSubgroup`). So \(y\) is the image of a positive real point \(t_0\), and the image \(x\) of \(t_0\) in the adelic points of \(P_G\) lies in the positive split component of `fam.top` and maps to \(z\) in the adelic points of \(G\). The point \(z\) is central in the adelic points of \(G\) (`canonicalSubgroup_le_center`).

**Fibrewise change of variables.** By `normOneQuotientIso`, \(e\) induces a measurable equivalence from the norm-one rational quotient of \(M_G\) to \([G]^1\), and by `normOneQuotientIsoHaar` it carries the quotient measure of \(M_G\) to \(t\) times the measure of \([G]^1\), for a real \(t>0\). A compact subgroup lies in the norm-one subgroup (`compactSubgroup_le_normOneSubgroup`), so every \(k\in K\) is a point of \(G(\mathbb A)^1\), and right translation by \(k\) is a homeomorphism of \([G]^1\) that preserves its measure (`measurePreserving_rightTranslate_normOneRationalQuotientHaarMeasure`, which uses the right invariance of the norm-one Haar measure for the connected reductive group \(G\)). For \(k\in K\), let \(e_k\) be the composite of the two maps. Then \(e_k\) is a measurable equivalence that carries the quotient measure of \(M_G\) to \(t\) times the measure of \([G]^1\).

**The integrands.** Let \(I(k,m)=\psi(x\,\dot m\,k)\,\overline{u(x\,\dot m\,k)}\) be the integrand of hypothesis 4 at the point \(x\), and \(F_t(q)=\psi(\dot q)\,\overline{u(z\,\dot q)}\) the integrand of the conclusion. For \(k\in K\) and \(m\) in the quotient of \(M_G\), \(e_k(m)\) is the class of \(w=e(\dot m)\,k\), and its representative is \(g_0\,w\) for a rational point \(g_0\) (`LeftCosetSpace.exists_out_mk`). Since the image of \(x\) is \(z\), and using the invariance of \(\psi\) under the positive split centre and the rational points, the centrality of \(z\), and the rational invariance of \(u\),
\[
  I(k,m)=\psi(z\,w)\,\overline{u(z\,w)}=\psi(g_0\,w)\,\overline{u(z\,g_0\,w)}=F_t(e_k(m)).
\]

**Integrability.** By hypothesis 4, \(I\) is integrable for the product measure, so for almost every \(k\), and hence for some \(k_0\), the function \(m\mapsto I(k_0,m)=F_t(e_{k_0}(m))\) is integrable (`Integrable.prod_right_ae`). Transporting by the measurable equivalence \(e_{k_0}\) (`integrable_map_equiv`), \(F_t\) is integrable for \(t\) times the measure of \([G]^1\); as \(t\) is positive and finite, \(F_t\) is integrable on \([G]^1\).

**The integral.** For every \(k\), the change of variables by \(e_k\) (`integral_map_equiv`) gives \(\int I(k,m)\,dm=t\int_{[G]^1}F_t\). By Fubini's theorem (`integral_prod`) and since the Haar probability measure of \(K\) has mass one, the integral of \(I\) for the product measure is \(t\int_{[G]^1}F_t\). It is zero by hypothesis 4, and \(t\neq0\), so \(\int_{[G]^1}F_t=0\).

## Sources

P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023), 109107, p. 15, §3.4. The display just before (3.7) is, for a tempered form \(u\) on \(G\), \(\psi\in A^2(G)\) and \(X\in\mathfrak a_G\), the integral over \([G]^1\) of \(u(g\exp X)\,\overline{\psi(g\exp X)}\), without an integral over \(K\). Formula (3.7) defines, for a standard parabolic \(P\), \(\varphi\in A^2_P(G)\) and \(\psi\in A^{temp}_P(G)\), the pairing \((\varphi,\psi)^X_P\) as \(e^{-2\rho_P(X)}\) times the integral over \(M(\mathbb A)^1\times K\) of \(\varphi(\exp_P X\,m\,k)\,\overline{\psi(\exp_P X\,m\,k)}\), and \(A^{temp,c}_P(G)\) is the space of \(\psi\) for which these pairings vanish; `IsSquareIntegrableOrthogonal` is the Library's form of that vanishing, and the factor \(e^{-2\rho_P(X)}\) is nonzero, so it has no effect on integrability or vanishing. With \(z=\exp X\) central and \(\psi\) invariant under the positive split centre, the integrand of the display before (3.7) is \(u(z\,\dot q)\,\overline{\psi(\dot q)}\), the complex conjugate of the integrand of the conclusion above; complex conjugation preserves integrability and the vanishing of the integral. For \(P=G\) the two descriptions differ by the integral over \(K\), and the change of variables in the proof above shows that the integral over \(K\) times the quotient of \(M_G\) is a positive constant times the integral over \([G]^1\). The statement here is the resulting passage from the condition (3.7) for \(P=G\) to the condition on \([G]^1\) after translation by the positive split centre; the source does not state it separately. The proof of (4.6), pp. 17–18, works with the condition on \([G]^1\): it shows that the integral over \([G]^1\) of \(E_P(x\exp X,\varphi,\lambda)\,\overline{\psi(x\exp X)}\) vanishes for every \(\psi\in A^2(G)\). The present module does not use Eisenstein series. [Delorme 2023](https://doi.org/10.1016/j.aim.2023.109107)
