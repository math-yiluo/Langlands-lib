# Constant term and intertwining cocycle for smooth Kazhdan–Patterson sections

Let \(K\) be a number field and \(E\) the adelic Kazhdan–Patterson cover of
\(\mathrm{GL}_r(\mathbb A_K)\). The module uses the cover, rational splitting, section spaces
\(\mathcal F_0(\omega)\) and flat-family normalization of
[`KPCoverEisensteinInstance`](KPCoverEisensteinInstance.md). Both propositions range over all
sections in \(\mathcal F_0(\omega)\), including smooth sections of finite level with infinitely
many archimedean compact types.

For both given-data statements in `Langlands.KazhdanPatterson.WeilHilbertSymbol`, \(\omega\)
satisfies `IsKPNumberFieldEisensteinCharacter` and has a real exponent \(l\) by
`IsKPEisensteinExponent`. The parameter is \(\nu\in\mathbb C^r\) with
\((w\nu)_i=\nu_{w^{-1}(i)}\). `IsKPEisensteinContinuation` and
`IsKPIntertwiningContinuation` specify agreement with the series and intertwining integral,
respectively, for sufficiently regular \(\operatorname{Re}\nu\). The latter predicate removes
the flat twist at \(w\nu\) from the integral. The continuation functions and their domains
are universally quantified. Each `IsMeromorphicOn` premise is scalar at a fixed \(g\in E\)
and gives holomorphy on the specified open dense parameter set and meromorphy on
\(\mathbb C^r\).

## Borel constant term

`KPCoverSmoothConstantTerm` takes a continuation `EP` of the Eisenstein series of the flat
family through \(f\in\mathcal F_0(\omega)\), with domain `DP`, and for each permutation \(w\)
a continuation `M' w` of the intertwiner on \(f\), with domain `DM w`. At every
\(\nu\in\mathrm{DP}\cap\bigcap_w\mathrm{DM}(w)\) and \(g\in E\), it asserts

\[
C_B(\mathrm{EP}(\nu))(g)
  =\sum_{w\in\operatorname{Perm}(\mathrm{Fin}\,r)}
    [\mathrm{M}'(w,\nu)]_{w\nu}(g).
\]

Here \(C_B\) is `borelConstantTerm`, the iterated averages for the Haar probability measures on
the additive block quotients. The averages and intertwining integrals use the same
`kpNumberFieldUnipotentLiftFamily`. The brackets mean `flatBorelFamily` evaluated at \(w\nu\),
which restores the height factor removed by `IsKPIntertwiningContinuation`. The statement
installs `CompactSpace (AdeleQuotient K)` locally using
`Langlands.Global.compactSpace_adeleQuotient`.

For \(P=Q=B\) in Bernstein–Lapid (6.17), the auxiliary parabolics are \(B\), the two
operations around \(M(w,\nu)\) reduce to the identity and the final flat twist, and the
index set is the Weyl group. Kazhdan–Patterson, Proposition II.1.2, gives the covered
formula in the range of convergence. The proposition here states the equality for the
continued families on their common domain, as in the use of (6.17) in Bernstein–Lapid §8.5.

## Intertwining cocycle

`KPCoverSmoothIntertwiningCocycle` fixes \(w,w'\) and
\(\omega_1={}^{w}\omega\), expressed by `IsConjugateCharacter` for the rational lift of
the permutation matrix of \(w\). For \(f\in\mathcal F_0(\omega)\), `M₁` and `M₂` continue
the intertwiners for \(w\) and \(w'w\) on \(f\) with domains `D₁` and `D₂`. The premise
`M₁ ν ∈ 𝓕₀ ω₁` on `D₁` lets the second operator act on that section. For each
\(h\in\mathcal F_0(\omega_1)\), `MQ h` continues the intertwiner for \(w'\) on \(h\) with
one domain `DQ` for every \(h\) and \(g\). If \(\nu\in \mathrm D_1\cap\mathrm D_2\) and
\(w\nu\in\mathrm{DQ}\), the conclusion is the equality of functions on \(E\)

\[
\mathrm M_2(\nu)=\mathrm{MQ}\bigl(\mathrm M_1(\nu),w\nu\bigr).
\]

This is the order of composition in Bernstein–Lapid, Theorem 2.3 (5), and in
Kazhdan–Patterson, Theorem II.1.3, written in the fixed section spaces with the Weyl
transformation of the parameter explicit.

## Quantification over the cover data

In `Langlands.KazhdanPatterson`, `KPCoverSmoothConstantTermStatement` and
`KPCoverSmoothIntertwiningCocycleStatement` quantify over the same number-field,
Hilbert-symbol, rational splitting, topology, coefficient and measure data as
`KPCoverSmoothSectionsStatement`. In particular they assume `Function.Injective ε` and
`IsCovolumeOneAdeleHaar haar`. Each asserts its respective given-data proposition.

`KPCoverSmoothSectionsStatement` supplies the continuation, functional equation and
root-hyperplane assertions of Theorem 2.3 (1), (3), (4) and (6). The Fréchet clause
`IsKPFrechetMeromorphic` uses local neighbourhoods and domains that can depend on \(f\),
even though the scalar clauses give common open dense sets. To obtain the constant-term
identity one must justify passing the unipotent average through continuation and identify
the result at every parameter of the common domain. In the cocycle, the input
\(h=\mathrm M_1(\nu)\) itself varies with \(\nu\). Fréchet meromorphy for fixed sections
alone does not give a common Fréchet domain for this substitution or the composition
identity on one domain per character.

## Sources

- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*,
  J. Amer. Math. Soc. 37 (2024), 187–234. Literature ID
  `bernstein-lapid-2024-meromorphic-continuation-eisenstein`, file
  `Bernstein-Lapid--On the meromorphic continuation of Eisenstein series--2024.pdf`
  (file-level ID `bernstein-lapid-2024-meromorphic-continuation-eisenstein-published`),
  SHA-256 `6acbe78adf3a7ddff4be0caa92b169f0e609d1245f674a71fbc6989d6aef9268`.
  The geometric lemma in §6.10, equation (6.17), p. 208, gives the constant-term
  formula, used with meromorphic continuation in §8.5, pp. 224–225. Theorem 2.3 (5),
  p. 191, and §8.6, p. 225, give the cocycle. Theorem 2.3 (2) is the polynomiality
  assertion for function fields. [Journal article](https://doi.org/10.1090/jams/1020)
- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984),
  35–142. Literature ID `kazhdan-patterson-1984-metaplectic-forms`,
  SHA-256 `0f91142e8fc3814981fb77e3a3f05a7359ebd4a5e9afdf5386eb357cb4f2b57e`.
  §II.1, pp. 107–111 (PDF pp. 74–78), fixes the coefficient character and cover,
  defines the section spaces and the Eisenstein series, and gives the covolume-one
  measure, the constant term (Proposition II.1.2) and the cocycle (Theorem II.1.3).
  [Journal article](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
