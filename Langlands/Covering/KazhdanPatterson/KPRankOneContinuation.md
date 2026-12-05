# Continuation of the averaged inner value

This module computes the first of the two intertwiners of the rank-one
composite. Let \(g_1,g_2\) be lifts of a simple reflection
\((i,i+1)\). On test vectors, and averaged over representatives \(d\) of
\(F^\times/F^{\times n}\), the canonical scalar map of \(g_2\) at the
points \(g_1^{-1}\tilde u(dt)\) is an explicit function of \(t\). This
holds for every unramified parameter \(z\), not only in the convergence
chamber.

It is part of the rank-one case of Kazhdan–Patterson, *Metaplectic forms*,
Publ. Math. IHÉS 59 (1984), Theorem I.2.6 (printed pp. 67–68, PDF
pp. 34–35). The Laurent continuation itself is Proposition I.2.3(b) and the
continuation on p. 66. It enters only through the canonical scalar maps of
`Langlands.Covering.KazhdanPatterson.KPWeylCocycleReduction`, which are
built from families satisfying `IsKPRegularizedIntegralFamily`.

## Root characters and Laurent functions

- `kpUnramifiedRootCharacters_apply_unit`: the twisted root character
  \(\chi_z\) agrees with \(\chi\) on units.
- `kpUnramifiedRootCharacters_uniformizer'`: at the uniformizer,
  \(\chi_z(\varpi)=\chi(\varpi)\,z_i^n/z_{i+1}^n\).
- `isFiniteLaurentFunction_kpInverseTateFactor`: the reciprocal Euler
  factor \(L(\chi_z)^{-1}\) is a Laurent polynomial in \(z\).
- `isFiniteLaurentFunction_coord_zpow` and
  `isFiniteLaurentFunction_kpUnramifiedRootCharacters_zpow`: so are
  \(z_k^a\) and \(\chi_z(\varpi)^l\) for \(l\in\mathbb Z\).
- `isFiniteLaurentFunction_kpCanonicalScalarFamily`: the canonical map
  applied to the unramified sections of a fixed vector, evaluated at a
  fixed point, is a Laurent polynomial in \(z\).

## The substitution \(p=1+ut\)

`integral_comp_one_add_mul`:
\(\int_F\varphi(1+ut)\,du=|t|^{-1}\int_F\varphi(p)\,dp\) for \(t\ne0\).
`integrable_of_integrable_comp_one_add_mul` transfers integrability along
the substitution.

## The averaged inner value

Take test vectors \(f_N\) of a vector \(f\) with \(S_f(1)\ne0\) (module
`Langlands.Covering.KazhdanPatterson.KPRankOneTestVectors`). Take
representatives \(R\) of \(F^\times/F^{\times n}\), and levels \(N_d\) with
\(N_d+\operatorname{ord}d=M\). Write \(V\) for `kpRankOneInnerValue`
(module `Langlands.Covering.KazhdanPatterson.KPRankOneTateIntegrals`), with
\(E=L(\chi_z)^{-1}\) and \(T=\chi_z(\varpi)\). The pairing \(H\) is
assumed skew, with radical \(F^{\times n}\) in the first variable.

- `integrable_kpPowerClassWeight_averaged`: in the chamber the averaged
  inner integrand is integrable.
- `sum_kpCanonicalScalarFamily_dilate_eq_innerValue_of_mem`: in the
  chamber,
  \[
  \sum_{d\in R}|d|\;\kappa_{X,g_2}(z)\bigl(S_{f_{N_d}}\bigr)
     \bigl(g_1^{-1}\tilde u(dt)\bigr)
  =\varepsilon(g_1g_2)^{-1}\,|R|\,S_f(1)\,|t|^{-1}\,
     V(\operatorname{ord}t).
  \]
  This combines the averaging theorem `sum_kpCanonicalScalarFamily_dilate`,
  the substitution, and the chamber evaluation
  `kpInverseTateFactor_mul_integral_eq_innerValue`.
- `sum_kpCanonicalScalarFamily_dilate_eq_innerValue`: the same identity
  for all \(z\). Fix \(t\). The left side is a Laurent polynomial in \(z\),
  and so is the right side: \(L(\chi_z)^{-1}\) and the power
  \(\chi_z(\varpi)^{-\lfloor-(M+j)/n\rfloor}\) are Laurent, and the
  integrals over \(K_i\) do not depend on \(z\). The chamber is open and
  nonempty, so the two sides agree everywhere
  (`IsFiniteLaurentFunction.eq_of_eqOn_open`).
