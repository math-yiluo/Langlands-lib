# Reduction of `H¹ = 1` for quasi-split `E₈` to isotropy and centralizer inputs

Module: `Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE8IsotropyReduction`.

Let \(K\) be a totally complex number field and \(G\) a quasi-split, simply connected,
absolutely almost-simple group of type \(E_8\) over \(K\) (affine and locally of finite
type, with Tits index data whose simple vertices are numbered by `CartanMatrix.E 8`). The
statement `NumberFieldTotallyComplexQuasiSplitTypeE8Statement` of the module
`Rational/NumberFieldTypeE8TotallyComplexInputs` asserts that every cocycle of \(G\) on a
finite Galois field cover \(\operatorname{Spec} L\to\operatorname{Spec} K\) is trivial. This
module proves that it follows from four propositions, which it does not prove.

## Statement

`NumberFieldTotallyComplexQuasiSplitTypeE8IsotropyReductionStatement` is the implication

```lean
IsotropicTwistSplitLineReductionStatement.{u} →
  NumberFieldTotallyComplexTypeE8QuadraticTwistIsotropyStatement.{u} →
    NumberFieldTotallyComplexTypeE8CubicTwistIsotropyStatement.{u} →
      NumberFieldTotallyComplexTypeE8SplitLineCentralizerVanishingStatement.{u} →
        NumberFieldTotallyComplexQuasiSplitTypeE8Statement.{u}
```

It is proved by `numberFieldTotallyComplexQuasiSplitTypeE8_of_isotropyInputs`. The four
premises are the following. A *twist* of \(G\) by a cocycle \(\xi\) on a cover is an affine
group \(H\) over \(K\) with a family of isomorphisms from \(G\) over the cover whose
discrepancy, for the action of \(G\) on itself by conjugation, is \(\xi\).

- `IsotropicTwistSplitLineReductionStatement` (module
  `Rational/IsotropicTwistSplitLineReduction`), for a quasi-split group \(G\) over any field
  \(K\): if a twist of \(G\) by a cocycle \(\xi\) on a finite Galois field cover contains a
  closed copy of \(\mathbb G_m\), then on some finite Galois refinement
  \(\operatorname{Spec} M\to\operatorname{Spec} K\) of the cover there are a cochain \(g\)
  and a closed copy \(\nu\) of \(\mathbb G_m\) in \(G\) such that the refined cocycle twisted
  by \(g\) takes its values in the centralizer of \(\nu\).
- `NumberFieldTotallyComplexTypeE8QuadraticTwistIsotropyStatement` and
  `NumberFieldTotallyComplexTypeE8CubicTwistIsotropyStatement` (module
  `Rational/NumberFieldTotallyComplexTypeE8CyclicReduction`): every affine twist of \(G\) by
  a cocycle on a Galois field cover of degree \(2\), respectively \(3\), contains a closed
  copy of \(\mathbb G_m\). Both quantify over totally complex number fields \(K\) and
  quasi-split simply connected groups \(G\) over \(K\) (affine and locally of finite type)
  with Tits index data numbered by `CartanMatrix.E 8`. The degree-\(3\) premise also takes
  `IsAbsolutelyAlmostSimple G` as a hypothesis; the degree-\(2\) premise takes no such
  hypothesis, so it asserts the isotropy for every such \(G\).
- `NumberFieldTotallyComplexTypeE8SplitLineCentralizerVanishingStatement` (same module): for
  \(K\) and \(G\) as above, a closed copy \(\nu\) of \(\mathbb G_m\) in \(G\) and a smooth
  closed subgroup \(C\) of \(G\) representing the centralizer of \(\nu\), every cocycle of
  \(C\) on a finite Galois field cover of \(K\) is trivial.

## Proof

**Isotropic twists.** The theorem
`numberFieldTotallyComplexTypeE8IsotropicTwistVanishing_of_splitLine` derives
`NumberFieldTotallyComplexTypeE8IsotropicTwistVanishingStatement` (module
`Rational/TypeE8QuinticTwistCasesReduction`) from the first and the last premise: for \(K\)
and \(G\) as above and a cocycle \(\xi\) on a finite Galois field cover
\(\operatorname{Spec} L\to\operatorname{Spec} K\) of any degree, if a twist of \(G\) by
\(\xi\) contains a closed copy of \(\mathbb G_m\), then \(\xi\) is trivial. Indeed, the
first premise gives a finite Galois extension \(M\) of \(K\) containing \(L\), a cochain
\(g\) and a closed copy \(\nu\) of \(\mathbb G_m\) in \(G\) such that the refinement of
\(\xi\) to \(\operatorname{Spec} M\), twisted by \(g\), has values in the centralizer of
\(\nu\). This centralizer is represented by a smooth closed subgroup \(j : C\to G\)
(`torusCentralizer_hasSmoothClosedRepresentative`; \(G\) is smooth because it is
quasi-split, hence connected reductive), and since \(j\) is a monomorphism the twisted
refinement lifts to a cocycle of \(C\) on \(\operatorname{Spec} M\). The last premise makes
the lift trivial. Hence the twisted refinement, the refinement, and finally \(\xi\) itself
(`GaloisCocycle.isTrivial_of_refine`, as \(M/L\) is finite Galois) are trivial. This is the
second half of the proof of `numberFieldTotallyComplexTypeE8QuadraticCubic_of_inputs`, used
here for covers of every degree.

**Degrees 2 and 3.** `numberFieldTotallyComplexTypeE8QuadraticCubic_of_inputs` (module
`Rational/NumberFieldTotallyComplexTypeE8CyclicReduction`) derives
`NumberFieldTotallyComplexTypeE8QuadraticCubicStatement` from the four premises.

**Degree 5.** `numberFieldTotallyComplexTypeE8Quintic_of_isotropicTwistVanishing` (module
`Rational/NumberFieldTotallyComplexTypeE8QuinticIsotropicReduction`) derives
`NumberFieldTotallyComplexTypeE8QuinticStatement` from the cases of degree \(2\) and \(3\)
and the vanishing for isotropic twists.

**All finite Galois covers.** `numberFieldTotallyComplexQuasiSplitTypeE8_of_inputs` (module
`Rational/NumberFieldTotallyComplexTypeE8Reduction`) derives the conclusion from the cases
of degree \(2\), \(3\) and \(5\) and two further inputs, which are theorems. That proof
first replaces a cocycle \(\xi\) of \(G\), after refining the cover and twisting by a
cochain, by the image in \(G\) of a cocycle \(\tau\) of a maximal torus \(T\) of \(G\).
Then:

- `typeE8MaximalTorusCocycleOrder` (module `Rational/TypeE8MaximalTorusCocycleOrderProof`)
  says that some power \(\tau^{2^a3^b5^c}\), the image of \(\tau\) under the endomorphism
  \(t\mapsto t^{2^a3^b5^c}\) of \(T\), is a trivial cocycle of \(T\) (the proof there takes
  the \(60\)-th power, \(a=2\), \(b=c=1\)); the statement concerns cocycles of the
  commutative group \(T\), not of \(G\).
- `numberFieldTorusCocycleCyclotomicSplitting` (module
  `Rational/NumberFieldTorusCyclotomicSplittingProof`) says that a cocycle of a torus over a
  number field with a trivial \(m\)-th power becomes a trivial cocycle of the torus after
  base change to every field containing a primitive \(N\)-th root of unity, for some
  \(N>0\) whose prime factors divide \(m\). It is a statement about the cohomology class of
  \(\tau\); it does not assert that \(T\) splits.

So \(\tau\), and with it its image in \(G\), becomes trivial over \(K(\zeta_N)\) with the
prime factors of \(N\) among \(2,3,5\). The extension \(K(\zeta_N)/K\) is a tower of cyclic
steps of degree \(2\), \(3\) and \(5\), and the cases of those degrees, applied to the base
changes of \(G\) to the intermediate fields (again totally complex number fields, over which
\(G\) stays quasi-split, simply connected and absolutely almost simple of type \(E_8\)), let
the image of \(\tau\) in \(G\) descend step by step as a trivial cocycle; hence \(\xi\) is
trivial.

## Origin

The implication assembles the proof of \(H^1(K,G_0)=1\) for the split group \(G_0\) of type
\(E_8\) over a totally imaginary number field in V. Platonov and A. Rapinchuk, *Algebraic
Groups and Number Theory* (1994), §6.8, a theorem of Chernousov. There the reduction to
Galois covers of prime degree \(p\in\{2,3,5\}\) (Theorem 6.29) is on printed pp. 377–378,
where a cocycle is reduced to a cocycle of a maximal torus whose order divides a product of
powers of \(2\), \(3\), \(5\) (Proposition 6.21, printed pp. 375–377), and the class of that
torus cocycle is killed by a cyclotomic extension whose degree has only those prime factors.
Proposition 6.22 (printed p. 378) shows that a class whose twist is isotropic is trivial; in
the inner case it passes to the centralizer of a maximal split torus, whose semisimple part
is simply connected of smaller rank. Lemma 6.31 (printed pp. 379–380) gives the isotropy of
the twists for \(p=2\). Lemma 6.32 (printed pp. 380–381) shows, for \(p=3\), that the twist
is either isotropic or contains a proper semisimple subgroup whose type is not a product of
factors of type \(A\). In the proof of Theorem 6.29 (printed pp. 381–382) the second case
is excluded because, the theorems being already established in smaller rank, every
semisimple group of smaller rank whose type is not a product of factors of type \(A\) is
isotropic (via Theorem 6.26); this is carried out for \(E_6\) and \(E_7\), and for \(E_8\)
the book states that the argument is analogous (p. 382). The case \(p=5\) is on
printed pp. 386–396. The four premises isolate the steps of that proof which this module
does not carry out: the passage from an isotropic twist to the centralizer of a split line
and the vanishing on that centralizer (an adaptation of Proposition 6.22 in which the
maximal split torus is replaced by a single split line; the vanishing rests on the
vanishing theorem for simply connected groups of smaller rank), the isotropy of
Lemma 6.31 for \(p=2\), and, for \(p=3\), the isotropy that Lemma 6.32 together with the
lower-rank argument in the proof of Theorem 6.29 yields for type \(E_8\). The statement is
not in the book in this form.
