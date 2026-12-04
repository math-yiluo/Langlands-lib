# The basic cuspidal theory of covered standard Levis of GL_r from its four inputs

Module `Langlands.Covering.KazhdanPatterson.CoverCuspidalTheoryReduction`,
namespace `Langlands.KazhdanPatterson`.

Use the notation of `Langlands.Covering.KazhdanPatterson.CoverCuspidalEmbedding`
and `Langlands.Covering.KazhdanPatterson.CoverCuspidalAssociates`.
\(\widetilde M_I\) = `kpStandardLevi σ I`, \(r^K_J\) = `kpLeviJacquet`,
\(i^K_I\) = `kpLeviInduction`, and cuspidality is `IsKPStandardCuspidal`.
A Weyl associate from `I` to `I'` in \(\widetilde M_K\) is an element
`g ∈ kpStandardLevi σ K` with `KPWeylAssociate σ I I' g` conjugating
\(\widetilde M_I\) onto \(\widetilde M_{I'}\).

The module proves the finite-length assertion of Bernstein–Zelevinsky
Theorem 2.8 and the implication (iv) ⇒ (i) of Theorem 2.9(a) inside every
covered standard Levi subgroup. The combined result is

```
theorem kpLeviCuspidalTheory_of_inputs
    (hgeo : KPLeviParabolicGeometryStatement.{u})
    (hst : KPLeviParabolicStagesStatement.{u})
    (hgl : KPLeviCuspidalGeometricLemmaStatement.{u})
    (hsplit : KPLeviCuspidalSplittingStatement.{u}) :
    KPLeviCuspidalTheoryStatement.{u}
```

The target `KPLeviCuspidalTheoryStatement` and the first two inputs are in
`Langlands.Covering.KazhdanPatterson.CoverCuspidalTheoryStatements`. The
geometric lemma and the cuspidal splitting statements are in
`Langlands.Covering.KazhdanPatterson.CoverCuspidalInputStatements`.

## Sources

- I. N. Bernstein and A. V. Zelevinsky, *Induced representations of
  reductive p-adic groups. I*, Ann. Sci. ENS (4) 10 (1977), 441–472
  (literature ID `bernstein-zelevinsky-1977-induced-i`, SHA-256
  `8424600228ab72c5937e45edceefcae410a2a0b8f5ebf282185691542aa89092`). Theorems 2.8 and
  2.9 are on printed pp. 447–448 (PDF pp. 8–9). Corollary 2.13 and the
  proofs in §2.14 (Theorem 2.8) and §2.15 (1) (Theorem 2.9, (iv) ⇒ (i))
  are on printed p. 449 (PDF p. 10).
- E. Kaplan and D. Szpruch, *A note on the representation theory of
  central extensions of reductive p-adic groups*, Comm. Algebra 51 (2023),
  4363–4371 (literature ID `kaplan-szpruch-2023-central-extensions`, SHA-256
  `a1d8dd15ccce446b61ddd6f14766dbb194ade104968a776d621f64eeaf55d0cb`). Section 3,
  printed p. 4369 (PDF p. 8), treats Theorems 2.8 and 2.9 of
  Bernstein–Zelevinsky for finite central extensions.

## Cuspidal support

- `exists_kpLeviCuspidalQuotient_and_embedding` from
  [CoverCuspidalEmbedding](CoverCuspidalEmbedding.md) supplies a
  surjection \(r^K_L\tau\to\omega\) onto an irreducible cuspidal `ω`
  for some `L ⊆ K`. The arguments below use this surjection.
- `isSubquotient_kpLeviJacquet_of_isSubquotient` shows that if `τ` is a
  subquotient of `A` and `ω` a quotient of \(r^K_L\tau\), then `ω` is a
  subquotient of \(r^K_L A\). It uses the geometry statement for exactness of
  \(r^K_L\) and applies transitivity of subquotients
  (`smoothSubquotientTransitivity`).
- `exists_conjugate_iso_of_isSubquotient_kpLeviJacquet` uses the geometric
  lemma and the splitting statement. If `ρ` on \(\widetilde M_I\) and
  `ω` on \(\widetilde M_L\) are irreducible and cuspidal and `ω` is a
  subquotient of \(r^K_L(i^K_I\rho)\), then \(\omega\cong{}^g\rho\) for
  a Weyl associate `g` from `I` to `L` in \(\widetilde M_K\)
  (Corollary 2.13 (b), (c)). The irreducible `ω` is a
  subquotient of some grade of the geometric filtration
  (`exists_conjugation_iso_of_finiteFiltration`). Irreducibility rules out
  the zero grades. The first clause of the splitting statement
  (Bernstein–Zelevinsky 2.4 (a), (d)) rules out the grades
  \(i^L_{J'}({}^g\rho)\) with `J' ⊂ L`. The grade is therefore a full grade
  \({}^g\rho\), whose irreducibility makes it isomorphic to `ω`.

## Theorem 2.9, (iv) ⇒ (i)

`kpLeviCuspidalData_associate_of_common_subquotient` proves the third
clause of `KPLeviCuspidalTheoryStatement`. If an
irreducible `τ` of \(\widetilde M_K\) is a subquotient of \(i^K_I\rho\) and
of \(i^K_{I'}\rho'\) with `ρ`, `ρ'` irreducible and cuspidal, then
\(\rho'\cong{}^g\rho\) for a Weyl associate `g` from `I` to `I'` in
\(\widetilde M_K\). As in §2.15 (1) of Bernstein–Zelevinsky, choose
`L` and `ω` by `exists_kpLeviCuspidalQuotient_and_embedding`. Then `ω` is
a subquotient of \(r^K_L(i^K_I\rho)\) and of \(r^K_L(i^K_{I'}\rho')\), so
\(\omega\cong{}^{g_1}\rho\) and \(\omega\cong{}^{g_2}\rho'\). The element
\(g = g_2^{-1}g_1\) lies in \(\widetilde M_K\), is a Weyl associate
(`KPWeylAssociate.mul`, `KPWeylAssociate.inv`), and
\(\rho'\cong{}^{g_2^{-1}}\omega\cong{}^g\rho\)
(`conjugationDataIsoSymm`, `conjugationDataIsoTrans`).

## Finite-length assertion of Theorem 2.8

`kpLeviInduction_hasFiniteLength_of_inputs` proves finite length of
\(i^K_I\rho\) for irreducible cuspidal `ρ`, the second clause of
`KPLeviCuspidalTheoryStatement`. The argument of §2.14 measures a
representation by the sum of the lengths of its Jacquet modules \(r^K_L\).
Here `L` ranges over all subsets of `K` with `|L| = |I|`. The proof
applies `exactFamilyLengthBound` to this family of functors.

- Each \(r^K_L\) is exact (`kpLeviJacquet_mapsShortExactIntertwiners`).
- Each \(r^K_L(i^K_I\rho)\) has finite length
  (`kpLeviJacquet_kpLeviInduction_hasFiniteLength_of_card_eq`).
- The family detects every irreducible subquotient `T` of \(i^K_I\rho\).
  `exists_kpLeviCuspidalQuotient_and_embedding` gives `L` with an irreducible
  cuspidal quotient `ω` of \(r^K_L T\neq 0\), and
  `exists_conjugate_iso_of_isSubquotient_kpLeviJacquet` gives a Weyl
  associate from `I` to `L`, so `|L| = |I|` by the geometry statement.

`exactFamilyLengthBound` then gives a finite composition series of
\(i^K_I\rho\), whence finite length (`repLength_eq_of_hasSimpleFactors`).

## The assembly

`kpLeviCuspidalTheory_of_inputs` combines
`kpLeviCuspidalEmbedding_of_geometry_stages` (embedding in Theorem 2.5),
`kpLeviInduction_hasFiniteLength_of_inputs` (finite length in Theorem 2.8),
`kpLeviCuspidalData_associate_of_common_subquotient` (Theorem 2.9,
(iv) ⇒ (i)) and `kpLeviInduction_exists_hom_ne_zero_of_conjugate`
(Theorem 2.9, (i) ⇒ (ii)).
