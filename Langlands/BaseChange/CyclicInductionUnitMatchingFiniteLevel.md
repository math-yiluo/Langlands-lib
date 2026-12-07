# Unit matching outside a finite set of places for cyclic induction

Henniart–Herb, *Automorphic Induction for GL(n) (over Local Nonarchimedean
Fields)*, §7.8 (printed pp. 169–171) and §8.5 (printed p. 175), compare the
simple trace formulas for test functions that are the units of the
spherical Hecke algebras outside a finite set \(S\) of places. The set
\(S\) contains the places ramified in \(E/F\), the places of small residue
characteristic and the places where the chosen data are not integral, and
at the other finite places the fundamental lemma makes the units match.
This module gives that finite set in the coordinates of the Library's
`CyclicInductionUniformTraceComparisonStatement` (module
`Langlands.TraceFormula.CyclicInductionUniformTraceComparison`), for the
character \(\chi \circ \det\) on \(\mathrm{GL}_{ml}(\mathbb A_K)\)
(`cyclicInductionAdelicDetCharacter`). The fundamental lemma
`CyclicInductionFundamentalLemmaStatement` is a premise of the statement;
this module does not prove it.

## Statement

`CyclicInductionUnitMatchingFiniteLevelStatement` (universe level `u` of
\(K\) and \(L\)) assumes `CyclicInductionFundamentalLemmaStatement.{u, u}`
and takes:

- number fields \(K\), \(L\) with \(L\) finite over \(K\), integers
  \(m > 0\) and \(l\), and a generator \(\sigma\) making \(L/K\) cyclic of
  degree \(l\) (`IsCyclicAlgebra σ l`);
- a \(K\)-basis \(b\) of \(L\) whose elements are algebraic integers;
- a unitary Hecke character \(\chi\) of \(K\) whose kernel is exactly the
  image of the idele-class norm from \(L\) (`χ.HasNormKernel L`);
- \(e_0 \in L\), \(e_0 \neq 0\), with
  \(\sigma e_0 = (-1)^{m(l-1)} e_0\);
- a finite set \(T\) of places of \(K\).

It asserts that there is a finite set \(S_0 \supseteq T\) of places of
\(K\) such that at every finite place \(v \notin S_0\), for all Haar
measures \(\mu_G\) on \(\mathrm{GL}_{ml}(K_v)\) and \(\mu_H\) on
\(\mathrm{GL}_m(K_v \otimes_K L)\) giving `glUnitSet K (m * l) (.inr v)`
\(= \mathrm{GL}_{ml}(\mathcal O_v)\) and `localUnitSet K L m (.inr v)`
\(= \mathrm{GL}_m(\)`localIntegers K L v`\()\) volume one, the indicators of
these two subgroups match (`AreWeightedTransferMatching`) for

- the restriction embedding along the basis \(1 \otimes b\),
- the weight \(g \mapsto \omega(g)\), where \(\omega\) is
  `cyclicInductionAdelicDetCharacter K (m * l) χ hχ` and \(g\) is placed at
  \(v\) by `AdelicGroupPoints.ofPlace` and `localGLEquiv`,
- the transfer factor `cyclicInductionPlaceFactor b χ hχ σ e₀ (.inr v)`.

The measurable structures on the local groups are the local instances
`generalLinearInductionMatchingLocalMeasurable` and
`generalLinearInductionMatchingLocalBorel`, as in
`CyclicInductionUniformTraceComparisonStatement`. The conclusion for
\(v \notin S_0\) is that statement's hypothesis on the finite places outside
\(S_0\), with \(\omega = \chi \circ \det\) and the local transfer factors
`cyclicInductionPlaceFactor`.

`cyclicInductionUnitMatchingFiniteLevel` proves it.

## Proof

1. `cyclicInductionFiniteLevel` (module
   `Langlands.TraceFormula.CyclicInductionFiniteLevel`), with \(n = ml\),
   gives a finite set \(S\) of finite places outside which every place of
   \(L\) above \(v\) has ramification index one, \(ml\) is smaller than the
   residue characteristic, and \(e_0\) and \(e_0^{-1}\) are integral at
   every place of \(L\) above \(v\).
2. `GeneralLinearIntegralFamily.eventually_mem_localIntegers_iff` (module
   `Langlands.TraceFormula.GeneralLinearIntegralFamilyCoordinates`), applied
   to \(b\) reindexed by `ULift (Fin l)`, shows that at all but finitely
   many finite places \(v\) an element of \(K_v \otimes_K L\) lies in
   `localIntegers K L v` exactly when its coordinates in the basis
   \(1 \otimes b\) lie in \(\mathcal O_v\). Let \(B\) be the finite set of
   the other places.
3. Take \(S_0 = T \cup \{v : v \in S \cup B\}\). For a finite place
   \(v \notin S_0\), \(1 \otimes e_0\) and \(1 \otimes e_0^{-1}\) lie in
   `localIntegers K L v` by `mem_localIntegers_iff_finiteTensorCoordinates`
   (module `Langlands.TraceFormula.LocalIntegralProduct`), since their
   coordinates at the places \(w\) above \(v\) are the images of
   \(e_0^{\pm 1}\) in \(L_w\).
4. By `cyclicInductionAdelicDetCharacter_ofPlace` (module
   `Langlands.TraceFormula.CyclicInductionAdelicDetCharacter`), the weight
   is `(cyclicInductionPlaceCharacter χ hχ (.inr v)).comp
   GeneralLinear.determinant`. Then
   `areWeightedTransferMatching_unramifiedPlaceUnit` (module
   `Langlands.BaseChange.CyclicInductionUnramifiedPlaceUnitMatching`) gives
   the matching.
