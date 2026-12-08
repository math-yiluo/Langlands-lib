# The Borel constant term on all smooth sections from the Fréchet continuation

Let \(K\) be a number field and \(E\) the adelic Kazhdan–Patterson cover of
\(\mathrm{GL}_r(\mathbb A_K)\), with the data, section spaces \(\mathcal F_0(\omega)\) and
flat-family normalization of [`KPCoverEisensteinInstance`](KPCoverEisensteinInstance.md). This
module derives the Borel constant-term formula of
[`KPCoverSmoothCocycleStatement`](KPCoverSmoothCocycleStatement.md) from the meromorphic
continuation of the Eisenstein series in Fréchet form on all sections.

## Statements

- `Langlands.KazhdanPatterson.KPCoverSmoothConstantTermReductionStatement` is the implication

  `KPCoverSmoothSectionsStatement → KPCoverSmoothConstantTermStatement`.

  The theorem `kpCoverSmoothConstantTermStatement_of_smoothSections` proves it. It uses only
  the first clause of `KPCoverSmoothSectionsStatement`, the given-data proposition
  `KPCoverSmoothEisensteinMeromorphicContinuation`. The other clauses are not used, and the
  premise `Function.Injective ε` serves only to instantiate `KPCoverSmoothSectionsStatement`.
- `Langlands.KazhdanPatterson.WeilHilbertSymbol.kpCoverSmoothConstantTerm_of_eisensteinMeromorphicContinuation`
  is the given-data form. For fixed cover data and a Haar measure with
  `IsCovolumeOneAdeleHaar haar`, `KPCoverSmoothEisensteinMeromorphicContinuation` implies
  `KPCoverSmoothConstantTerm`: for \(f\in\mathcal F_0(\omega)\), every continuation `EP` of
  \(E(f,\nu)\) with domain `DP`, every family of intertwining continuations `M' w` with
  domains `DM w`, every \(\nu\in\mathrm{DP}\cap\bigcap_w\mathrm{DM}(w)\) and every \(g\in E\),

  \[
  C_B(\mathrm{EP}(\nu))(g)=\sum_{w}[\mathrm M'(w,\nu)]_{w\nu}(g).
  \]

## Why the Fréchet form is used

The premises of `KPCoverSmoothConstantTerm` make \(\nu\mapsto \mathrm{EP}(\nu)(g)\)
meromorphic separately for each \(g\). The Borel constant term integrates over \(g\), so
passing it through the continuation needs local bounds that are uniform for \(g\) in compact
sets. The Fréchet form `IsKPFrechetMeromorphic` provides them: near every parameter the
continuation takes values in one Fréchet space of functions of uniform moderate growth.
Bernstein and Lapid argue in the same way in §8.5: the constant-term formula (6.17) holds in the
range of convergence and extends to the continued families.

## Proof

Fix \(\omega\), its exponent \(l\), a section \(f\), the continuations and the parameter
\(\nu\). Let \(\Psi\) be the continuation in Fréchet form of \(E(f,\cdot)\) given by
`KPCoverSmoothEisensteinMeromorphicContinuation`.

1. **The two continuations agree.** Both `EP` and \(\Psi\) agree with the Eisenstein series
   for sufficiently regular parameters. These parameters form a nonempty open set, so the
   identity theorem for meromorphic functions (`IsMeromorphicOn.eq_of_eqOn_isOpen`), applied
   at each \(g\), gives \(\mathrm{EP}(\nu)=\Psi(\nu)\) wherever both are holomorphic.
2. **Uniform local denominators.** The identity representation of \(\mathrm{GL}_r\) gives a
   positive matrix embedding (`exists_positiveMatrixEmbedding_of_isClosedSubgroup`).
   `IsKPFrechetMeromorphic` for this embedding and
   `exists_uniform_of_isMeromorphicOn` give the following near every \(\nu_0\): a scalar
   function \(a\), analytic at \(\nu_0\) and not identically zero near it; an open
   \(W\ni\nu_0\); and numerators \(H(\nu,g)\), holomorphic in \(\nu\in W\). Each \(H(\nu,\cdot)\)
   is continuous and left invariant under the rational lift of \(\mathrm{GL}_r(K)\). The
   numerators are bounded on \(W\times C\) for every compact \(C\subset E\), because the growth
   weight is continuous by `RepresentationGrowth.continuous_adelicHeight`. Finally
   \(a(\nu)\,\mathrm{EP}(\nu)(g)=H(\nu,g)\) on \(W\cap\mathrm{DP}\). This identity first holds on
   the dense set where the Fréchet representative is regular, and continuity extends it.
3. **Regularity on the domain.** At every \(\nu_0\in\mathrm{DP}\), the quotient \(H/a\)
   extends to a locally uniformly holomorphic family equal to `EP` near \(\nu_0\)
   (`exists_uniform_extension_of_division`). Hence \(\mathrm{EP}(\nu_0)\) is continuous
   (`continuous_of_locallyUniform`) and left invariant under the rational lift, and `EP`
   satisfies `IsLocallyUniformHolomorphicAt` on `DP` at \(\nu_0\).
4. **The constant term as a domain integral.** `exists_continuous_compatibleBorelLift`
   gives a continuous lift of the upper unipotent radical compatible with
   `kpNumberFieldUnipotentLiftFamily`. For a continuous function \(\varphi\) invariant under the
   rational lift, `borelConstantTerm_eq_patternIntegral` writes \(C_B(\varphi)(x)\) as an
   integral over a measurable fundamental domain with compact closure, `patternAdeleDomain`.
   This step uses the covolume-one measure. The private lemma
   `borelPatternIntegral_eq_borelWhittakerDomainIntegral` identifies this integral with
   `borelWhittakerDomainIntegral` for the trivial character. The domain itself is not compact
   in general, but it lies in a compact set `C` (`patternAdeleDomain_subset_compact`). The
   image of `C` under \(y\mapsto \mathrm{Lf}(y)\,g\) is compact, and the bounds of step 2 on
   this image bound the integrands uniformly.
5. **The left side is meromorphic with domain `DP`.** By steps 3 and 4 and
   `exists_differentiableOn_borelWhittakerDomainIntegral`, the function
   \(\nu\mapsto C_B(\mathrm{EP}(\nu))(g)\) is holomorphic on `DP`. Near any \(s_0\), take a ball
   in the neighbourhood \(W\) of step 2. On that ball, \(a(\nu)\,C_B(\mathrm{EP}(\nu))(g)\) is the
   domain integral of \(H(\nu,\cdot)\), which is holomorphic by
   `differentiableOn_borelWhittakerDomainIntegral` and the compact bounds. This gives the local
   quotient presentations required by `IsMeromorphicOn`.
6. **The right side is meromorphic on \(\bigcap_w\mathrm{DM}(w)\).** This finite intersection of
   open dense sets is open and dense. Let \(t_0\) be the chosen Iwasawa diagonal of the
   projection of \(g\). The term of \(w\) is
   \(\nu\mapsto \delta_{w\nu}(t_0)\,\mathrm M'(w,\nu)(g)\), where \(\delta_{w\nu}\) is
   `borelHeightCharacter` at `kpWeylParameter w ν`. It is the product of an entire function and
   a meromorphic one, restricted to the intersection. The finite sum is therefore meromorphic
   there.
7. **Agreement in the range of convergence.** Let \(R_1\) be at least the regularity bounds of
   `EP` and of every `M' w`. The set of parameters in the convergence set of the exponent
   \(l\) that are \(R_1\)-regular is open and nonempty
   (`isOpen_kpEisensteinConvergenceSet_inter_regular`). On this set, `EP` is the Eisenstein
   series and each `M' w` is the intertwining integral. There
   `kpBorelConstantTerm_kpEisensteinSeries_flatBorelFamily`, the Kazhdan–Patterson
   constant-term formula in the range of convergence, gives the identity.
   `IsMeromorphicOn.eq_of_eqOn_isOpen` then gives it at every
   \(\nu\in\mathrm{DP}\cap\bigcap_w\mathrm{DM}(w)\).

The private lemmas `exists_uniformDenominator_of_frechet` and `regular_of_uniformDenominator`
carry out steps 2 and 3. They follow the argument of the lemmas of the same names in
[`KPEisensteinUniformHolomorphyProof`](KPEisensteinUniformHolomorphyProof.md), stated here for
a continuation `EP` that is matched with the Fréchet continuation only on its own domain.

## Sources

- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*,
  J. Amer. Math. Soc. 37 (2024), 187–234. Literature ID
  `bernstein-lapid-2024-meromorphic-continuation-eisenstein`, file
  `Bernstein-Lapid--On the meromorphic continuation of Eisenstein series--2024.pdf`
  (file-level ID `bernstein-lapid-2024-meromorphic-continuation-eisenstein-published`),
  SHA-256 `6acbe78adf3a7ddff4be0caa92b169f0e609d1245f674a71fbc6989d6aef9268`.
  Theorem 2.3 (1), p. 191, and the Corollary at the end of §8.6, p. 226, give the
  continuation in Fréchet form. The geometric lemma in §6.10, equation (6.17), p. 208, is the
  constant-term formula, which §8.5, pp. 224–225, extends to the continued families.
- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984),
  35–142. Literature ID `kazhdan-patterson-1984-metaplectic-forms`,
  SHA-256 `0f91142e8fc3814981fb77e3a3f05a7359ebd4a5e9afdf5386eb357cb4f2b57e`.
  Proposition II.1.2, §II.1, pp. 107–111 (PDF pp. 74–78), gives the constant term of the
  Eisenstein series in the range of convergence.
