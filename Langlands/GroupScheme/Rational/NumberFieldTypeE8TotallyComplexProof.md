# Groups of type \(E_8\) over totally complex number fields

Module: `Langlands.GroupScheme.Rational.NumberFieldTypeE8TotallyComplexProof`.

`numberFieldTotallyComplexTypeE8` proves `NumberFieldTotallyComplexTypeE8Statement.{u}`
(module `Langlands.GroupScheme.Rational.NumberFieldTypeE8HasseReduction`) in every universe
`u`. Let \(K\) be a totally complex number field and \(G\) an affine, locally finite-type
group scheme over \(\operatorname{Spec} K\) that is simply connected and absolutely
almost simple, with Tits index data \(d\) whose simple vertices are numbered by
`CartanMatrix.E 8`. Then \(G\) is quasi-split (`IsQuasiSplit G`), and every cocycle of \(G\)
on a finite Galois field cover \(\operatorname{Spec} L \to \operatorname{Spec} K\) is
trivial.

## Proof

The proof is an assembly of three results proved in other modules; it adds no new argument.

1. `numberFieldTotallyComplexTypeE8_of_quasiSplit` (module
   `Langlands.GroupScheme.Rational.NumberFieldTypeE8TotallyComplexInputs`) derives the
   statement from two propositions,
   `TypeE8QuasiSplitOfQuasiSplitCohomologyStatement` and
   `NumberFieldTotallyComplexQuasiSplitTypeE8Statement`. The second, applied to the
   quasi-split groups of type \(E_8\) over \(K\), supplies the hypothesis of the first, so
   \(G\) is quasi-split; the second applied to \(G\) itself then makes the cocycles of \(G\)
   trivial.
2. `typeE8QuasiSplitOfQuasiSplitCohomology` (module
   `Langlands.GroupScheme.Rational.TypeE8QuasiSplitProof`) proves
   `TypeE8QuasiSplitOfQuasiSplitCohomologyStatement`: over any field, if every cocycle of
   every quasi-split simply connected absolutely almost-simple group of type \(E_8\) on a
   finite Galois field cover is trivial, then every simply connected absolutely
   almost-simple group of type \(E_8\) is quasi-split.
3. `numberFieldTotallyComplexQuasiSplitTypeE8` (module
   `Langlands.GroupScheme.Rational.NumberFieldTotallyComplexQuasiSplitTypeE8Proof`) proves
   `NumberFieldTotallyComplexQuasiSplitTypeE8Statement`: over a totally complex number
   field, every cocycle of a quasi-split simply connected absolutely almost-simple group of
   type \(E_8\) on a finite Galois field cover is trivial.

The theorem is the term
`numberFieldTotallyComplexTypeE8_of_quasiSplit typeE8QuasiSplitOfQuasiSplitCohomology
numberFieldTotallyComplexQuasiSplitTypeE8`, with all three results taken at the universe
`u`.

## Origin

V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory* (Academic Press, 1994),
Chapter 6. Proposition 6.16(A) (printed p. 335) concludes from \(H^1(K, G_0) = 1\), for the
split simply connected group \(G_0\) of type \(E_8\), that every \(K\)-group of type \(E_8\)
is split. Its proof: the Dynkin diagram of \(E_8\) has no nontrivial symmetry, so the
\(K\)-forms of \(G_0\) are classified by \(H^1(K, \bar G_0)\) with \(\bar G_0\) the adjoint
group, and \(\bar G_0 = G_0\) in type \(E_8\). Step 2 is this argument over an arbitrary
field, with quasi-split groups in place of the split one. Chernousov's theorem
(V. Chernousov, 1989), presented in §6.8, printed pp. 375–396, gives \(H^1(K, G_0) = 1\)
over a totally imaginary number field \(K\); step 3 is its form for the quasi-split groups
of type \(E_8\) over such a field. Together they give that every group of type \(E_8\) over
such a field is quasi-split and has trivial \(H^1\).
