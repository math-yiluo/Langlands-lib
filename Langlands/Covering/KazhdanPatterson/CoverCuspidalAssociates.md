# Associate cuspidal data inside covered standard Levis of GL_r

Module `Langlands.Covering.KazhdanPatterson.CoverCuspidalAssociates`,
namespace `Langlands.KazhdanPatterson`.

Use the notation of `Langlands.Covering.KazhdanPatterson.CoverCuspidalEmbedding`.
\(\widetilde M_I\) = `kpStandardLevi σ I`, \(r^K_J\) = `kpLeviJacquet`,
\(i^K_I\) = `kpLeviInduction`, and cuspidality is `IsKPStandardCuspidal`. A
*Weyl associate* is an element `g ∈ kpStandardLevi σ K` with
`KPWeylAssociate σ I I' g` (it lifts a permutation matrix) and a proof
`hg` that \(x\in\widetilde M_{I'}\iff g^{-1}xg\in\widetilde M_I\). Then
\({}^g\rho\) = `(conjugationFunctor g hg).obj ρ` is the representation
\(x\mapsto\rho(g^{-1}xg)\) of \(\widetilde M_{I'}\).

The module proves Theorem 2.9, (i) ⇒ (ii), of Bernstein–Zelevinsky inside
every covered standard Levi subgroup. It assumes
`KPLeviParabolicGeometryStatement` and `KPLeviParabolicStagesStatement`
(module `Langlands.Covering.KazhdanPatterson.CoverCuspidalTheoryStatements`)
and `KPLeviCuspidalGeometricLemmaStatement` and
`KPLeviCuspidalSplittingStatement` (module
`Langlands.Covering.KazhdanPatterson.CoverCuspidalInputStatements`).

## Sources

- I. N. Bernstein and A. V. Zelevinsky, *Induced representations of
  reductive p-adic groups. I*, Ann. Sci. ENS (4) 10 (1977), 441–472
  (literature ID `bernstein-zelevinsky-1977-induced-i`, SHA-256
  `8424600228ab72c5937e45edceefcae410a2a0b8f5ebf282185691542aa89092`). Theorem 2.4 (b),
  printed p. 447 (PDF p. 8). Theorem 2.9 and Geometrical Lemma 2.12 are
  on printed p. 448 (PDF p. 9). Corollary 2.13 and the proof of 2.9
  (i) ⇒ (ii) in §2.15 (2) are on printed p. 449 (PDF p. 10).
- E. Kaplan and D. Szpruch, *A note on the representation theory of
  central extensions of reductive p-adic groups*, Comm. Algebra 51 (2023),
  4363–4371 (literature ID `kaplan-szpruch-2023-central-extensions`, SHA-256
  `a1d8dd15ccce446b61ddd6f14766dbb194ade104968a776d621f64eeaf55d0cb`). Section 3,
  printed p. 4369 (PDF p. 8), treats Theorems 2.8 and 2.9 of
  Bernstein–Zelevinsky for finite central extensions, with the conjugation
  functor of a lift of a Weyl element.

## Subquotients

- `subsingleton_of_isSubquotient` shows that every subquotient of a zero
  representation is zero.

## Consequences of the geometric lemma

The geometric lemma statement gives, for a cuspidal `ρ` of
\(\widetilde M_I\) and `I, J ⊆ K`, a finite filtration of
\(r^K_J(i^K_I\rho)\) whose grades are zero, or \({}^g\rho\) for a Weyl
associate `g` from `I` to `J` (the *full* grades, one for each class of
such `g` modulo \(\widetilde M_I\)), or \(i^J_{J'}({}^g\rho)\) for a proper
`J' ⊂ J` with `|J'| = |I|`.

- `subsingleton_kpLeviJacquet_kpLeviInduction_of_card_lt` proves
  \(r^K_L(i^K_I\rho) = 0\) when `|L| < |I|`. A full grade would give a
  Weyl associate from `I` to `L`, impossible because the geometry
  statement makes Weyl associates preserve the number of simple roots. A
  proper-induction grade would need `J' ⊂ L` with `|J'| = |I| > |L|`.
  All grades vanish, so the filtered object does
  (`objectRepFiltrationSubsingleton`).
- `isSubquotient_kpLeviJacquet_kpLeviInduction_of_conjugate` shows that
  \(\rho'\) is a subquotient of \(r^K_{I'}(i^K_I\rho)\) when
  \(\rho'\cong{}^g\rho\) for a Weyl associate `g` from `I` to `I'`. The last clause of
  the geometric lemma gives a full grade indexed by \(g_j\) with
  \(g_j^{-1}g\in\widetilde M_I\). That grade is
  \({}^{g_j}\rho\cong{}^g\rho\cong\rho'\) (the middle isomorphism is
  `conjugationFunctorObjIsoOfInvMulMem` of
  `Langlands.Covering.KazhdanPatterson.CoverLeviFunctorBasics`), and every grade of a finite
  filtration is a subquotient
  (`ObjectRepFiltration.smoothGradedObject_isSubquotient`).
- `IsKPStandardCuspidal.of_conjugate` gives cuspidality of \(\rho'\) under
  the same hypotheses. For `L ⊂ I'`, \(r^{I'}_L\rho'\) is a subquotient
  of \(r^{I'}_L r^K_{I'}(i^K_I\rho)\) by exactness of \(r^{I'}_L\)
  (`kpLeviJacquet_mapsShortExactIntertwiners` applied using compact
  containment for the radical, then `ExactSmoothTransport.map_isSubquotient`).
  Transitivity identifies the iterated Jacquet module with
  \(r^K_L(i^K_I\rho)\). Since `|L| < |I'| = |I|`, the previous vanishing
  result gives \(r^K_L(i^K_I\rho)=0\), so \(r^{I'}_L\rho'=0\).
- `kpLeviJacquet_kpLeviInduction_hasFiniteLength_of_card_eq` proves
  finite length of \(r^K_{I'}(i^K_I\rho)\) for irreducible cuspidal `ρ`
  when `|I'| = |I|`. A proper-induction grade would
  need `J' ⊂ I'` with `|J'| = |I'|`, so every grade is zero or a conjugate
  of the irreducible `ρ`, hence of length at most one
  (`RationalPointFamily.repLength_le_one_of_iso_conjugation`), and
  `RationalPointFamily.smooth_hasFiniteLength_of_filtration_grades_le_one`
  applies.

## First adjointness and Theorem 2.9, (i) ⇒ (ii)

- `exists_kpLeviInduction_hom_ne_zero_of_surjective` uses the geometry
  statement and a surjection \(q : r^K_I A\to B\) onto a nonzero `B` to construct an
  intertwiner \(f : A\to i^K_I B\) and a vector `x` with \(f(x)\neq 0\).
  The map `f` is `CuspidalEmbedding.adjointOfJacquetMap` of `q` (after
  identifying \(\widetilde M_I\) with its copy inside \(\widetilde M_K\)).
  If `f` were zero, the first-adjointness equivalence
  `FirstAdjointness.equiv` would make `q` zero, contradicting
  surjectivity onto a nonzero representation.
- `kpLeviInduction_exists_hom_ne_zero_of_conjugate` proves the fourth clause
  of `KPLeviCuspidalTheoryStatement`. If `ρ` is irreducible and cuspidal
  on \(\widetilde M_I\), `g` is a Weyl
  associate from `I` to `I'` and \(\rho'\cong{}^g\rho\), there is an
  intertwiner \(i^K_I\rho\to i^K_{I'}\rho'\) that is nonzero on some
  vector. The proof follows §2.15 (2) of Bernstein–Zelevinsky.
  The representation \(\rho'\) is irreducible
  (`smooth_isIrreducible_of_iso_pullback`) and cuspidal
  (`IsKPStandardCuspidal.of_conjugate`). It is a subquotient of
  \(X = r^K_{I'}(i^K_I\rho)\), which has finite length since
  `|I'| = |I|` (the geometry statement). The second clause of the
  splitting statement (Bernstein–Zelevinsky 2.4 (b)) makes \(\rho'\) a
  quotient of `X`, and first adjointness gives the nonzero intertwiner.
