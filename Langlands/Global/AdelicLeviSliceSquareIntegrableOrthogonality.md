# Square-integrable orthogonality from a finite expansion on the Levi

Let \(F\) be a number field and \(G\) a group scheme over \(F\) whose structure morphism is affine and locally of finite type and whose total space is affine. Let `fam` be a standard parabolic family of \(G\); it carries the connected reductivity of \(G\). Let \(Q\) be a standard index of the family, \(P_Q\) its parabolic, \(M_Q\) its standard Levi, and \(K\) a subgroup of the adelic points of \(G\). Write \(\iota\) for the map from the adelic points of \(M_Q\) to those of \(G\), \(K_M=\iota^{-1}(K)\), \(M_Q(\mathbb A)^1\) for the norm-one subgroup `normOneSubgroup` of the adelic points of \(M_Q\), and \([M_Q]^1\) for the quotient `NormOneRationalQuotient` of \(M_Q(\mathbb A)^1\) by the rational points, with its measure `normOneRationalQuotientHaarMeasure`. Let `rho` be a matrix representation of \(G\), `hsmooth` the smoothness of \(G\) of some relative dimension and `hcalc` adelic differential commutator data for \(G\); they define the square-integrable inducing forms on \(G\). On \(M_Q\) the corresponding data are the restriction of `rho` to \(M_Q\), the smoothness of the Levi given by the family, and the commutator data that this smoothness provides.

The module has one definition, `IsLeviNormOneOrthogonal`, one statement, `LeviSliceSquareIntegrableOrthogonalityStatement`, and its proof, `leviSliceSquareIntegrableOrthogonality`.

## The orthogonality condition on the Levi

`IsLeviNormOneOrthogonal Q rho hKM u`, for a function \(u\) on the adelic points of \(M_Q\) and a proof `hKM` that \(K_M\) is compact, says: for every square-integrable automorphic form \(\psi\) of \(M_Q\) and every \(z\) in the positive split centre of \(M_Q\), the function

\[
  q\ \longmapsto\ \psi(\dot q)\,\overline{u(z\,\dot q)}
\]

on \([M_Q]^1\) is integrable, and its integral is zero. Here

- a square-integrable automorphic form of \(M_Q\) is a function satisfying `IsSquareIntegrableInducedForm` for \(K_M\), the restricted data, and the top index of the intrinsic standard family of \(M_Q\), whose parabolic is \(M_Q\) itself;
- the positive split centre is `RestrictionSplitCentre.canonicalSubgroup F M_Q`, a subgroup of the adelic points of \(M_Q\); by `RestrictionSplitCentre.imageSubgroup_eq_canonicalSubgroup` it is the image of the positive real points of the split component \(A_Q\);
- \(\dot q\) is the representative `Quotient.out q` in \(M_Q(\mathbb A)^1\) of the point \(q\). The definition evaluates both functions at this chosen representative. It makes no assumption on \(u\): when \(u\) is left invariant under the rational points of \(M_Q\), as \(\psi\) is, the integrand does not depend on the choice of representatives, and for other \(u\) the condition refers to this particular choice.

The condition is that of `IsSquareIntegrableOrthogonal` for the group \(M_Q\) and its top parabolic, without the integration over the compact subgroup: `IsSquareIntegrableOrthogonal` integrates \(\varphi(x\,\dot m\,k)\,\overline{f(x\,\dot m\,k)}\) over \(k\) in the compact subgroup and \(m\) in the norm-one quotient, where \(\varphi\) is the square-integrable inducing form and \(f\) the tested function, while `IsLeviNormOneOrthogonal` has no compact variable. Both predicates use the same order of the factors: the square-integrable form is the unconjugated factor and the tested function is conjugated. `IsLeviNormOneOrthogonal` evaluates \(\psi\) at the chosen norm-one representative \(\dot q\) and \(u\) at its translate \(z\,\dot q\) by the positive split centre.

## The statement

`LeviSliceSquareIntegrableOrthogonalityStatement Q rho hsmooth hcalc` is the following implication. Assume

1. \(K\) is a maximal compact subgroup of the adelic points of \(G\) (`IsMaximalCompactSubgroup`);
2. \(K_M\) is a maximal compact subgroup of the adelic points of \(M_Q\);
3. \(K_M\) is an Iwasawa compact for the minimal parabolic of the intrinsic standard family of \(M_Q\) (`IsIwasawaCompact`);
4. `rho` is a closed embedding (`IsClosedSubgroup rho`).

Let \(\kappa\) be a finite type, \(f\) a function on the adelic points of \(G\), and, for \(a\in\kappa\), \(c_a\) a function on \(K\) and \(u_a\) a function on the adelic points of \(M_Q\). Assume

5. every \(c_a\) is continuous;
6. for every \(k\in K\) and every adelic point \(m\) of \(M_Q\),
   \[
     f(\iota(m)\,k)=\delta_Q^{1/2}(m)\sum_{a\in\kappa}c_a(k)\,u_a(m),
   \]
   where \(\delta_Q^{1/2}\) is `halfModulus Q`, evaluated at the image of \(m\) in the adelic points of \(P_Q\);
7. every \(u_a\) satisfies `IsLeviNormOneOrthogonal Q rho`, with the compactness of \(K_M\) taken from hypothesis 2.

Then \(f\) satisfies `IsSquareIntegrableOrthogonal K rho hsmooth hcalc Q`, with the compactness of \(K\) taken from hypothesis 1: for every square-integrable inducing form \(\varphi\) of \(P_Q\) and every \(x\) in the positive split component of \(Q\), the function

\[
  (k,q)\ \longmapsto\ \varphi(x\,\dot q\,k)\,\overline{f(x\,\dot q\,k)}
\]

on \(K\times[M_Q]^1\) is integrable for the product of the Haar probability measure of \(K\) and the measure of \([M_Q]^1\), and its integral is zero.

No measurability, growth, invariance or central character is assumed of \(f\), \(c_a\) or \(u_a\) beyond hypotheses 5–7. The integrability in the conclusion comes from the integrability contained in hypothesis 7.

## Proof

Let \(\varphi\) be a square-integrable inducing form of \(P_Q\).

**Expansion of \(\varphi\).** `nestedLeviInducingProfiles`, for the nested pair \(Q\le Q\) and under hypotheses 1–4, gives a natural number \(r\), functions \(v_t\) on the adelic points of \(M_Q\) and continuous functions \(c'_t\) on \(K\), for \(t<r\), such that every \(v_t\) is a square-integrable inducing form for the index `intrinsicStandardIndex Q Q` of the intrinsic standard family of \(M_Q\), and every normalized slice `normalizedRelativeLeviSlice x k φ` equals \(\sum_t c'_t(k)\,v_t\). By `intrinsicStandardIndex_self` that index is the top index, so every \(v_t\) is a square-integrable automorphic form of \(M_Q\) in the sense above. At the relative split coordinate \(x=0\) the relative split point is the identity (`relativeSplitAdelicPoint_zero`), so the slice is \(m\mapsto\delta_Q^{-1/2}(m)\,\varphi(\iota(m)\,k)\), and since the half modulus does not vanish,

\[
  \varphi(\iota(m)\,k)=\delta_Q^{1/2}(m)\sum_{t<r}c'_t(k)\,v_t(m).
\]

**The split point.** A point \(x\) of the positive split component of \(Q\) is the image of a positive real point \(t_0\) of the split component \(A_Q\). Let \(z\) be the image of \(t_0\) in the adelic points of \(M_Q\). It lies in the positive split centre of \(M_Q\), and the image of \(x\) in the adelic points of \(G\) is \(\iota(z)\). So \(x\,\dot q\,k=\iota(z\,\dot q)\,k\) in the integrand. Put \(H=\delta_Q^{1/2}(z)\). The half modulus is multiplicative and equals one on \(M_Q(\mathbb A)^1\) (`parameterPower_map_of_mem_normOne`), so \(\delta_Q^{1/2}(z\,\dot q)=H\). By `topInducingInvariance`, a square-integrable automorphic form of \(M_Q\) is left invariant under the positive split centre: \(v_t(z\,m)=v_t(m)\).

**The integrand.** With the two expansions, the integrand at \((k,q)\) is

\[
  H\,\overline H\sum_{t<r}\sum_{a\in\kappa}
  \bigl(c'_t(k)\,\overline{c_a(k)}\bigr)\cdot\bigl(v_t(\dot q)\,\overline{u_a(z\,\dot q)}\bigr).
\]

**Each term.** Fix \(t\) and \(a\). The function \(k\mapsto c'_t(k)\,\overline{c_a(k)}\) is continuous on the compact group \(K\), hence integrable. By hypothesis 7 for \(u_a\), applied to \(\psi=v_t\) and \(z\), the function \(q\mapsto v_t(\dot q)\,\overline{u_a(z\,\dot q)}\) is integrable on \([M_Q]^1\) with integral zero. The product of an integrable function of \(k\) and an integrable function of \(q\) is integrable for the product measure (`Integrable.mul_prod`), and its integral is the product of the two integrals (`integral_prod_mul`), which is zero.

**Conclusion.** The integrand is a constant times a finite sum of integrable functions with zero integral; it is integrable and its integral is zero.

## Sources

P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023), 109107. On p. 15, §3.4, (3.7) defines the pairing \((\varphi,\psi)^X_P\) of \(\varphi\in A^2_P(G)\) and \(\psi\in A^{temp}_P(G)\) as an integral over \(M(\mathbb A)^1\times K\), and the space \(A^{temp,c}_P(G)\) of the \(\psi\) for which it vanishes for all \(\varphi\) and \(X\); `IsSquareIntegrableOrthogonal` is the Library's form of that vanishing, described on the page of the module `AdelicTemperedVanishingReduction`. For \(P=G\) the pairing is the integral over \([G]^1\) displayed just before (3.7), of \(u(g\exp X)\,\overline{\psi(g\exp X)}\) for a tempered form \(u\) and \(\psi\in A^2(G)\): there the square-integrable form is the conjugated factor and both arguments are translated. For the group \(M_Q\), write \(z=\exp X\) for the point of the positive split centre and \(\dot q\) for the norm-one representative. The point \(z\) is central, so \(\dot q\,z=z\,\dot q\), and a square-integrable automorphic form \(\psi\) of \(M_Q\) is invariant under the positive split centre (`topInducingInvariance`), so \(\psi(z\,\dot q)=\psi(\dot q)\). Hence Delorme's integrand is \(u(z\,\dot q)\,\overline{\psi(\dot q)}\), the complex conjugate of the integrand \(\psi(\dot q)\,\overline{u(z\,\dot q)}\) of `IsLeviNormOneOrthogonal`; complex conjugation preserves integrability and the vanishing of the integral, so the two conditions agree. `IsLeviNormOneOrthogonal` does not require \(u\) to be tempered. In the parabolic formula (3.7) the square-integrable form \(\varphi\) is the unconjugated factor, as in `IsSquareIntegrableOrthogonal`, and the integral carries the factor \(e^{-2\rho_P(X)}\); this factor is nonzero, so it has no effect on integrability or on the vanishing of the integral. The normalized restriction to the Levi, with the factor \(\delta_Q^{-1/2}\), is (3.5), p. 14. On p. 16, (4.1) characterizes the relative Eisenstein series \(E^Q_P\) by its restrictions to \(M_Q\,k\), \(k\in K\), which are Eisenstein series of \(M_Q\). On pp. 17–18, (4.6) and its proof state that for a proper standard parabolic \(P\) of \(G\), \(\varphi\in A^2_P(G)\) and imaginary \(\lambda\), the Eisenstein series \(E_P(\cdot,\varphi,\lambda)\) lies in \(A^{temp,c}(G)\): its integral over \([G]^1\) against every \(\psi\in A^2(G)\), after translation by \(\exp X\) with \(X\in\mathfrak a_G\), vanishes. For the group \(M_Q\) in place of \(G\) this is the kind of condition that hypothesis 7 asks of the functions \(u_a\). The statement here is the step from such an orthogonality on \(M_Q\) to the orthogonality (3.7) for \(P_Q\), for a function whose restrictions to \(M_Q\,k\) are finite combinations, with coefficients continuous in \(k\), of fixed functions on \(M_Q\); the source does not state this step separately, and this module does not apply it to Eisenstein series. [Delorme 2023](https://doi.org/10.1016/j.aim.2023.109107)
