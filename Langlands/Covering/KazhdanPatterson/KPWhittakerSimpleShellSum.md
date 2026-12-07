# The cutoff integral of a simple intertwiner as a sum of shell integrals

Let \(F\) be a nonarchimedean local field with order `FML.ord F`, lattices
`FML.lattice F j` (the elements of order at least \(j\)), shells `ordShell k` (the
elements of order exactly \(k\)), normalized absolute value \(|\cdot|\) and residue
cardinality \(q\). Let \(\sigma\) be a central cocycle of \(\mathrm{GL}_{r+1}(F)\)
with values in the \(n\)-th roots of unity, \(P\) a principal series character of
the cover, \(s_i\) a simple transposition with a lift \(g\) (`hg`), and \(\psi\) an
additive character.

The module `Langlands.Covering.KazhdanPatterson.KPWhittakerSimpleMatrix` defines
`kpSimpleWhittakerCutoffIntegral hn P ψ i hg μF b K' v`: the integral over
\(t\neq 0\) of \(\psi(t^{-1})\,\Phi(t)\), where \(\Phi(t)\) is the torus evaluation
at the permuted coordinate \(b'\) of the inducing representation at the covered
diagonal factor \(\gamma_t\), applied to \(v\). The integral is cut off to the \(t\)
whose root element `kpWhittakerSimpleRoot σ D hn i.rev t⁻¹` lies in \(K'\). This
file evaluates that integral as a finite sum of shell integrals. The evaluation
follows Kazhdan and Patterson (*Metaplectic forms*, Section I.3, Lemma I.3.3 on
printed pp. 77–78, its proof on pp. 81–83). There the integral is decomposed by the
absolute value of the root coordinate \(z=t^{-1}\). The terms with \(|z|>q\) vanish
because the integrand is invariant under principal units and \(\psi\) has conductor
the valuation ring. The terms with \(|z|\le 1\) form a geometric series. This file
supplies the two properties of \(\Phi\) that those steps use, a unit law and a
scaling law. It then applies the summation theorem
`integral_indicator_inv_mem_eq_add_geometric` of the module
`Langlands.Covering.KazhdanPatterson.KPTameShellCutoff`.

## Principal units are \(n\)-th powers

`exists_pow_eq_one_add`: if \(|n|=1\) and \(\operatorname{ord} x>0\), then
\(1+x=y^n\) for some \(y\in F\). The proof applies Hensel's lemma to
\(X^n-(1+x)\) at the approximate root \(1\): the valuation ring is complete, hence
Henselian, and the derivative \(n\) is a unit since \(|n|=1\). The declaration
`Langlands.Geometry.Building.exists_pow_eq_of_sub_one_mem` states the same root
extraction for a general Henselian local ring. This file does not import its
module.

## Root coordinates in a subgroup

`kpWhittakerSimpleRoot_zero` and `kpWhittakerSimpleRoot_neg` complete the
additivity `kpWhittakerSimpleRoot_add`: the simple root map \(a\mapsto u_i(a)\) is
a homomorphism from \(F\) to the Whittaker subgroup. Hence for a subgroup \(K\) the
root coordinates \(\{a : u_i(a)\in K\}\) form an additive subgroup
`kpSimpleRootPreimage σ D hn i K` (`mem_kpSimpleRootPreimage`).

`superdiagonalSum_kpWhittakerSimpleRoot`: the first superdiagonal entries of the
projection of \(u_i(a)\) sum to \(a\).
`exists_kpSimpleRootPreimage_subset_lattice`: if \(K\) is compact, its root
coordinates lie in a lattice `FML.lattice F (-N)`. The superdiagonal sum is
continuous (`GeneralLinear.UpperUnipotent.superdiagonalSumContinuous`,
`continuous_kpWhittakerProjection`), so it maps \(K\) to a compact set, and compact
sets lie in a lattice (`exists_subset_lattice_of_isCompact`).

## The shell function

`kpSimpleShellUnits hn P i hg b v t`, for \(t\in F^\times\), is the integrand above
without the character:
\(\Phi(t)=\mathrm{ev}_{b'}\bigl(\mathrm{Ind}(\gamma_t)\,v\bigr)\), where
\(b'\) = `torusPermutationConj σ hg b`, \(\mathrm{Ind}\) = `kpBorelInducing` and
\(\gamma_t\) = `kpSimpleWhittakerGaussFactor σ hn i g hg t`.
`kpSimpleShellFunction` extends it by \(0\) at \(t=0\)
(`kpSimpleShellFunction_of_ne_zero`, `kpSimpleShellFunction_units`).

- `kpSimpleShellUnits_eq`: \(\Phi(t)=|t|^{-1}\,\mathrm{ev}_{b'}(\rho(\tilde\gamma_t)v)\),
  where \(\tilde\gamma_t\) = `kpSimpleGaussTorus hn i hg t` is the covered diagonal
  element and \(\rho\) the torus representation. This is
  `torusEvaluation_kpBorelInducing_gaussFactor`.
- `torusEvaluation_smul`: the torus evaluations are \(\mathbb C\)-linear.
- `kpSimpleShellUnits_pow_mul`, `kpSimpleShellFunction_pow_mul` (power law): for
  \(y\in F^\times\) and \(t\neq 0\),
  \(\Phi(y^n t)=\chi(y)\,|y^n|^{-1}\,\Phi(t)\). Here \(\chi\) =
  `kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc` is the
  root power character of the central character at the root \((i+1,i)\), for a
  cocycle given on the torus by `torusPairing H c` (`hσ`). The law follows from
  `representation_kpSimpleGaussTorus_pow_mul`:
  \(\rho(\tilde\gamma_{y^n t})=\chi(y)\,\rho(\tilde\gamma_t)\).
- `kpSimpleShellFunction_one_add_mul` (unit law): suppose \(|n|=1\) and \(\chi\) is
  trivial on the units of absolute value one. Then
  \(\Phi((1+x)t)=\Phi(t)\) for \(\operatorname{ord} x\ge 1\) and \(t\neq 0\).
  Indeed \(1+x=y^n\) by `exists_pow_eq_one_add`, and \(|y|^n=|1+x|=1\) gives
  \(|y|=1\).
- `kpSimpleShellFunction_uniformizer_mul` (scaling law): for a unit \(\pi\) and
  \(a=\pi^{-n}\), \(\Phi(at)=\chi(\pi^{-1})\,|a|^{-1}\,\Phi(t)\) for \(t\neq 0\).
- `kpRootPowerCharacter_succ_castSucc_of_exceptional`: for an exceptional central
  character (`IsKPExceptionalCharacter`), \(\chi\) is \(|\cdot|^{-1}\). This is
  `kpRootPowerCharacter_exceptional` at the positions \((i+1,i)\).

## The shell sum

`kpSimpleWhittakerCutoffIntegral_eq_integral_indicator`: for a subgroup \(K'\), the
cutoff integral is the integral of \(\psi(t^{-1})\Phi(t)\) over the cutoff region
`invCutoff S` of the additive subgroup \(S\) = `kpSimpleRootPreimage σ D hn i.rev K'`.
The two integrands agree pointwise.

`ord_inv_pow_of_ord_eq_one`: if \(\operatorname{ord}\pi=1\), then
\(\operatorname{ord}\pi^{-m}=-m\).

`kpSimpleWhittakerCutoffIntegral_eq_shellSum`. Hypotheses:

- \(\mu_F\) is an additive Haar measure and \(|n|=1\);
- \(\chi\) is trivial on the units of absolute value one, and
  \(\|\chi(\pi^{-1})\|<1\) for some \(\pi\) of order one;
- \(\psi\) is trivial on the valuation ring and \(\psi(y)\neq 1\) for some \(y\) of
  order at least \(-1\);
- \(K'\) is a compact subgroup containing every \(u(a)\) with
  \(\operatorname{ord} a\ge -1\).

Conclusion:
\[
\int^{K'}\psi(t^{-1})\Phi(t)\,dt
=\int_{\operatorname{ord} t=1}\psi(t^{-1})\Phi(t)\,dt
+\bigl(1-\chi(\pi^{-1})\bigr)^{-1}\sum_{j=0}^{n-1}
\int_{\operatorname{ord} t=-j}\psi(t^{-1})\Phi(t)\,dt .
\]
The proof applies `integral_indicator_inv_mem_eq_add_geometric` to \(S\), to
\(g=\Phi\) and to \(a=\pi^{-n}\) with ratio \(\chi(\pi^{-1})\). The bound
\(S\subseteq\) `FML.lattice F (-N)` comes from compactness. The unit law gives the
invariance under principal units, and the scaling law gives the geometric
relation.

`kpSimpleWhittakerCutoffIntegral_eq_shellSum_of_eq_zpow`: if
\(\chi=|\cdot|^{-k}\) with \(k>0\), the hypotheses on \(\chi\) hold with \(\pi\) the
uniformizer `LocalField.uniformizer F`, and the geometric factor is
\((1-q^{-k})^{-1}\). For an exceptional character \(k=1\) by
`kpRootPowerCharacter_succ_castSucc_of_exceptional`.
