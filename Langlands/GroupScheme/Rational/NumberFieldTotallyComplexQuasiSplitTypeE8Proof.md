# `H¹ = 1` for quasi-split simply connected \(E_8\) over totally complex number fields

Module: `Langlands.GroupScheme.Rational.NumberFieldTotallyComplexQuasiSplitTypeE8Proof`.

`numberFieldTotallyComplexQuasiSplitTypeE8` proves
`NumberFieldTotallyComplexQuasiSplitTypeE8Statement.{u}` (module
`Langlands.GroupScheme.Rational.NumberFieldTypeE8TotallyComplexInputs`) in every universe
`u`. Let \(K\) be a totally complex number field and \(G\) a quasi-split, simply
connected, absolutely almost-simple group of type \(E_8\) over \(K\): an affine, locally
finite-type group scheme over \(\operatorname{Spec} K\) with Tits index data whose simple
vertices are numbered by `CartanMatrix.E 8`. Then every cocycle of \(G\) on a finite Galois
field cover \(\operatorname{Spec} L\to\operatorname{Spec} K\) is trivial, that is, the
coboundary of one point of \(G\) over \(\operatorname{Spec} L\).

## Proof

The proof is an assembly of results proved in other modules; it adds no new argument.

The reduction `numberFieldTotallyComplexQuasiSplitTypeE8_of_isotropyInputs` (module
`Rational/NumberFieldTotallyComplexTypeE8IsotropyReduction`) derives the statement from
four propositions. They are supplied as follows.

1. `IsotropicTwistSplitLineReductionStatement`, the passage from a twist containing a closed
   copy of \(\mathbb G_m\) to a refined cocycle with values in the centralizer of a closed
   copy of \(\mathbb G_m\) in \(G\): `isotropicTwistSplitLineReduction` (module
   `Rational/QuasiSplitIsotropicTwistSplitLineReduction`).
2. `NumberFieldTotallyComplexTypeE8QuadraticTwistIsotropyStatement`, isotropy of the twists
   of \(G\) by cocycles on quadratic Galois covers:
   `numberFieldTotallyComplexTypeE8QuadraticTwistIsotropy` (module
   `Rational/NumberFieldTotallyComplexTypeE8QuadraticTwistIsotropy`).
3. `NumberFieldTotallyComplexTypeE8CubicTwistIsotropyStatement`, isotropy of the twists by
   cocycles on cubic Galois covers: `numberFieldTotallyComplexTypeE8CubicTwistIsotropyReduction`
   (module `Rational/NumberFieldTotallyComplexTypeE8CubicTwistIsotropyReduction`) derives it
   from `NumberFieldTotallyComplexTypeE6IsotropyStatement`, which
   `numberFieldTotallyComplexTypeE6Isotropy` (module
   `Rational/NumberFieldTotallyComplexTypeE6IsotropyProof`) proves.
4. `NumberFieldTotallyComplexTypeE8SplitLineCentralizerVanishingStatement`, vanishing of the
   cocycles of the centralizer of a closed copy of \(\mathbb G_m\) in \(G\):
   `numberFieldTotallyComplexTypeE8SplitLineCentralizerVanishing_of_lowerRank` (module
   `Rational/NumberFieldTotallyComplexTypeE8SplitLineCentralizerVanishingReduction`) derives
   it from two vanishing statements in lower rank, which this module proves as separate
   theorems:
   - `numberFieldTotallyComplexQuasiSplitInnerTypeE6Vanishing` proves
     `NumberFieldTotallyComplexQuasiSplitInnerTypeE6VanishingStatement` (cocycles of inner
     quasi-split simply connected groups of type \(E_6\) over totally complex number fields
     are trivial on finite Galois field covers). It applies
     `numberFieldTotallyComplexQuasiSplitInnerTypeE6Vanishing_of_trialitarian` to the
     isotropy of trialitarian groups of type \(D_4\), obtained by
     `numberFieldTotallyComplexTrialitarianTypeD4Isotropy_of_quadraticQuasiSplit` and
     `numberFieldTrialitarianQuadraticQuasiSplit_of_totallyComplexVanishing` from
     `totallyComplexQuasiSplitTrialitarianCocycleVanishing`.
   - `numberFieldTotallyComplexTypeE7` proves `NumberFieldTotallyComplexTypeE7Statement`
     (the same vanishing for quasi-split simply connected groups of type \(E_7\)). It applies
     `numberFieldTotallyComplexTypeE7_of_inputs` (module
     `Rational/NumberFieldTotallyComplexTypeE7Reduction`) to the maximal-torus order bound
     `typeE7MaximalTorusCocycleOrder`, the cyclotomic splitting of torsion torus cocycles
     `numberFieldTorusCocycleCyclotomicSplitting`, and the vanishing on covers of degree
     \(2\) and \(3\), `numberFieldTotallyComplexTypeE7Cyclic` (module
     `Rational/NumberFieldTotallyComplexTypeE7Cyclic`).

Inside the reduction of the first paragraph, the four propositions give the vanishing on
Galois covers of degree \(2\) and \(3\) and the vanishing for cocycles whose twist contains a
closed copy of \(\mathbb G_m\); these give the vanishing on covers of degree \(5\); and the
cases of degree \(2\), \(3\) and \(5\) give all finite Galois covers, through the reduction
of a cocycle to a maximal torus, the exponent \(60\) of maximal-torus cocycles in type
\(E_8\), and a cyclotomic tower of cyclic steps of degree \(2\), \(3\) and \(5\).

## Origin

This is the totally complex case of Chernousov's theorem in type \(E_8\) (V. Chernousov,
1989), following V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory*
(Academic Press, 1994), §6.8, printed pp. 375–396 (PDF pp. 385–406). The book obtains
\(H^1(K, G_0) = 1\) for the quasi-split simply connected group \(G_0\) of type \(E_8\) over a
totally imaginary number field from Theorem 6.29 (printed p. 378) along a tower of cyclic
extensions of degrees \(2\), \(3\) and \(5\). In Theorem 6.29, Proposition 6.22 (printed
p. 378) reduces to isotropic twists, Lemma 6.31 (printed pp. 379–380) gives isotropy in
degree \(2\), Lemma 6.32 (printed pp. 380–381) and the lower-rank argument (printed
pp. 381–382) give it in degree \(3\), and the case \(p = 5\) is on printed pp. 386–396. The
four propositions above follow this division.
