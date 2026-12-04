# The residue expansion of the simple intertwiner at a trivial root character

This module proves the residue expansion in the proof of Lemma I.2.5 of
Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984),
§I.2, pp. 64–66, PDF pp. 31–33). For a simple reflection \(s_i\) and a
genuine inducing datum \(P\) whose root power character
\(\chi=\omega_P^n\circ\alpha_i^\vee\) (`kpRootPowerCharacter … i.castSucc i.succ`)
is trivial, the pole-cleared standard intertwiner \(J\) is given by
\[
J f(x)=\mu_F(\mathcal O^{\times n})\sum_{\xi\in R}|\xi|\,f(\gamma_\xi x),
\]
where \(R\) is a set of representatives of \(F^\times/F^{\times n}\) and
\(\gamma_\xi\) is the diagonal lift `kpSimpleResidueChangeLift σ g i ξ` of the
module `Langlands.Covering.KazhdanPatterson.KPRankOneIdentityResidueStatement`.
In the source the value of \(J\) at the trivial character is obtained by
analytic continuation in the unramified parameter, as the residue of the
standard integral. Here \(J\) is the Laurent continuation of
`IsKPRegularizedIntertwinerAt`. The module evaluates it along a real ray in
the parameter torus and uses the abstract residue limit
`tendsto_residue_integral` of the module
`Langlands.Covering.KazhdanPatterson.KPRankOneResidueLimit`.

Notation. \(a=i\), \(b=i+1\) are the positions of the simple root,
\(g\) is a lift of the permutation matrix of \(s_i\), \(\tilde u(t)\) is the
upper power lift `kpTransvectionPowerLift σ _ t` of the root \((a,b)\) and
\(\tilde u^-(t)\) the lower one. \(\varpi\) is a uniformizer, \(|\cdot|\) the
normalized absolute value, \(\mu_F\) an additive Haar measure (for the Borel
structure) and `exponent hϖ y` the Iwasawa exponent of a matrix
(`GeneralLinear.Iwasawa.exponent`).

## Iwasawa exponents

- `exponent_diagonalUnits_mul_eq`: left multiplication by a diagonal matrix
  adds the orders of its entries to the Iwasawa exponent. The proof
  conjugates the unipotent factor of an Iwasawa decomposition past the
  diagonal matrix (`Langlands.RankinSelberg.TwoBlockConvergence.diagonalUnits_conj_mem_upperUnipotent`).
- `kpUnramifiedIwasawaMultiplier_update_one`: at the parameter
  \((1,\dots,v,\dots,1)\) with \(v\) in position \(a\), the Iwasawa
  multiplier of the unramified twist is \(v^{\text{exponent}(y)_a}\).

## The ray and the Laurent continuation

- `rayUnit r` is the complex unit \(\max(r,\tfrac12)\), so that the ray
  \(\zeta_r=(1,\dots,\mathrm{rayUnit}\,r,\dots,1)\) is a continuous function
  of \(r\) with \(\zeta_1=1\) (`rayUnit_one`, `continuous_rayUnit`).
- `continuous_finiteLaurentEvaluation`: evaluation of a finite Laurent
  combination is continuous on \((\mathbb C^\times)^m\), by induction on the
  combination. `tendsto_finiteLaurentEvaluation_ray` follows: along the ray
  the evaluation tends to its value at \(1\) as \(r\to1^-\).
- `permutationInversions_simpleSwap`: the only positive root inverted by
  \(s_i\) is \((a,b)\).
- `kpUnramifiedRootCharacters_update_one`: when \(\chi\) is trivial, the root
  character of the twist by \(\zeta\) with \(\zeta_a=v\) and \(\zeta_b=1\) is
  the unramified character with uniformizer value \(v^n\)
  (`kpRootPowerCharacter_unramifiedTwist`). Hence the regularizing factor at
  \(\zeta_r\) is \(1-r^n\) for \(r\ge\tfrac12\)
  (`kpIntertwiningRegularizingFactor_ray`, `kpInverseTateFactor_character`)
  and \(\zeta_r\) lies in the convergence chamber for
  \(\tfrac12\le r<1\) (`ray_mem_kpUnramifiedConvergenceChamber`).
- `scalarValue_ndrec_weylTwist`, `scalarValue_kpUnramifiedIntertwinerAtOne`:
  the operator `kpUnramifiedIntertwinerAtOne` is the member at \(1\) of the
  family, transported along `unramifiedTwist_one`. On scalar values it is
  the member at \(1\) applied to the unramified section of \(f\), whose
  scalar values are those of \(f\) because the Iwasawa multiplier at \(1\)
  is \(1\).

## The integral on the ray

- `integral_kpInversionMeasure_simpleSwap`,
  `integrable_kpInversionMeasure_simpleSwap`: for a simple reflection the
  coordinate measure `kpInversionMeasure` is the image of \(\mu_F\) under
  \(t\mapsto\tilde u(t)\). The inversion roots form a one-point type, so
  the product measure is \(\mu_F\) (Mathlib's
  `measurePreserving_funUnique`), and the canonical lift with coordinate
  \(t\) is \(\tilde u(t)\) (`kpInversionLift_simpleSwap`).
- `scalarValue_ray_eq_integral`: for \(\tfrac12\le r<1\) the family at
  \(\zeta_r\), applied to the unramified section of \(f\) and evaluated at
  \(x\), equals
  \[
  (1-r^n)\int_F r^{e(t)}\,f(g^{-1}\tilde u(t)x)\,d\mu_F(t),\qquad
  e(t)=\mathrm{exponent}\bigl(g^{-1}\tilde u(t)x\bigr)_a,
  \]
  and the integrand is integrable. In the chamber the family is the
  regularizing factor times the standard integral
  (`IsKPRegularizedIntegralFamily`, `HasKPIntertwiningIntegral`). The
  scalar values of the unramified section are the Iwasawa multiplier times
  those of \(f\) (`unramifiedSectionEquiv_scalarValue`).

## The tail and the scaling law

- `exists_tail_eq`: there is \(N\) such that for \(\mathrm{ord}\,t\le-N\),
  \(f(g^{-1}\tilde u(t)x)=f(\gamma_tx)\) and
  \(e(t)=\mathrm{exponent}(x)_a-\mathrm{ord}\,t\). By the rank-one Gauss
  decomposition `inv_mul_kpTransvectionPowerLift_eq`,
  \(g^{-1}\tilde u(t)x=\tilde u(t^{-1})\,\gamma_tx\,k\) with
  \(k=x^{-1}\tilde u^-(t^{-1})x\). Since \(t\mapsto\tilde u^-(t)\) is
  continuous and \(\tilde u^-(0)=1\), for \(|t^{-1}|\) small the element
  \(k\) lies in an open subgroup that fixes \(f\) on the right and projects
  into \(\mathrm{GL}_{s+1}(\mathcal O)\) (`scalarValue_exists_openSubgroup`,
  `exists_ord_mem_of_mem_nhds_zero`). The factor \(\tilde u(t^{-1})\) lies in
  the lifted unipotent radical (`scalarValue_unipotent_mul`), and \(\gamma_t\)
  projects to the diagonal matrix with entry \(-t^{-1}\) at \(a\)
  (`ord_neg_inv`, `exponent_diagonalUnits_mul_eq`).
- `scalarValue_kpSimpleResidueChangeLift_pow_mul`: if \(\chi\) is trivial
  then \(f(\gamma_{w^nt}x)=|w|^{-n}f(\gamma_tx)\). By
  `kpSimpleResidueChangeLift_pow_mul`, \(\gamma_{w^nt}=m\gamma_t\) with
  \(m\) the central power section of the coroot of \((b,a)\) at \(w\). Its
  character value is \(\chi(w)^{-1}=1\) (`kpRootPowerCharacter_swap`), and
  its half modulus is \(|w|^{-n}\), since \(m\) projects to the coroot of
  \((a,b)\) at \(w^{-n}\) (`kpTorusModulus_of_kpRootDiagonal`).

## The expansion

`scalarValue_regularizedIntertwiner_simpleSwap`: if \(\chi\) is trivial,
\(\mu\) is the Haar measure of `IsKPIntertwiningHaarMeasure` for \(\mu_F\) and
\(J\) satisfies `IsKPRegularizedIntertwinerAt` for \(\mu\), then
\[
J f(x)=\mu_F(\mathcal O^{\times n})\sum_{\xi\in R}|\xi|\,f(\gamma_\xi x).
\]
Proof: by `eq_kpInversionMeasure`, \(\mu\) is the coordinate measure. Let
\(p\) be the Laurent combination giving the scalar value of the family at
\(f\) and \(x\). Along the ray, the evaluation of \(p\) at \(\zeta_r\) equals
\((1-r^n)\int_F r^{e(t)}h_1(t)\,d\mu_F(t)\) with
\(h_1(t)=f(g^{-1}\tilde u(t)x)\) continuous
(`continuous_scalarValue`, `continuous_kpTransvectionPowerLift_simple`).
By `exists_tail_eq` and the scaling law, `tendsto_residue_integral` applies
with \(G(\xi)=f(\gamma_\xi x)\), so these values tend to
\(\mu_F(\mathcal O^{\times n})\sum_\xi|\xi|G(\xi)\). They also tend to the
evaluation of \(p\) at \(1\), which is \(J f(x)\).
