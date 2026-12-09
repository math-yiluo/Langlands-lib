# A one-member segment inside a segment of length two or three (proof)

This module proves `KPSegmentSingletonBaseStatement` as `kpSegmentSingletonBase`: Lapid and
Mínguez, Lemma A.6 (for \(Z\)), and the case \([-1,1]\times[0]\) of their Lemma A.7, for the
Kazhdan–Patterson covers. A one-member segment \(\Delta_2\) weakly equivalent to a member of a
segment \(\Delta_1\) of length two, or to the middle member of a segment of length three, commutes with
\(\Delta_1\) (`KPSegmentsCommute`).

## Results

- `kpSegmentsCommute_singleton_middle`: for \(\Delta_1=[a,a+2]_\rho\) and a one-member segment
  \(\Delta_2\) weakly equivalent to \(\rho\nu_\rho^{a+1}\), \(Z(\Delta_1)\) and \(Z(\Delta_2)\) commute.
  The uniform Jacquet modules of \(Z(\Delta_1)\) and \(Z(\Delta_2)\) are the words
  \((\rho\nu_\rho^{a},\rho\nu_\rho^{a+1},\rho\nu_\rho^{a+2})\) and \((\rho\nu_\rho^{a+1})\)
  (`IsKPSegmentSocle.uniformJacquet_tensor`); `kpLine_middle_isIrreducible` gives the irreducibility
  of \(Z(\Delta_1)\times Z(\Delta_2)\), and `kpIrreducibleProductCommutationFor` the other order and the
  isomorphism.
- `kpSegmentSingletonBase`: the statement. For a segment of length two the member index is \(0\) or
  \(1\), handled by `kpSegmentsCommute_singleton_first` and `kpSegmentsCommute_singleton_last`
  (module `KPSingletonSegmentPairs`); for length three and the middle member,
  `kpSegmentsCommute_singleton_middle`.

## Route of the proof

The statements are those of Lapid and Mínguez, Lemma A.6 (for \(Z\)) and the case \([-1,1]\times[0]\)
in their proof of Lemma A.7; Kaplan, Lapid and Zou (p. 1083, the paragraph after Proposition 7.4)
refer to these results for the covers. The formal proof works with uniform Jacquet modules, counted
through the geometric lemma (Kaplan, Lapid and Zou, Proposition 5.7) by the block scalars of the
lifted \(n\)-th power of a uniformizer, which separate the twists \(\rho\nu^x\). Write
\(\nu_\rho=\nu^{s_0}\) for the reducibility exponent \(s_0\) of \(\rho\).

1. *Single-word exclusions* (`kpLine_false_of_middle_word`, and its mirror
   `kpLine_false_of_middle_word_down`): for \(\rho\) unitarizable, no irreducible representation has
   the single uniform Jacquet word \((\rho,\rho\nu_\rho,\rho)\), respectively
   \((\rho,\rho\nu_\rho^{-1},\rho)\). The unitarizable socle of the descending line
   (`descendingLine_socle_of_tensor`) and the semisimplicity of unitary products
   (`kpPairProduct_isIrreducible_of_semisimple`) would produce a word of multiplicity one occurring
   twice. These exclusions are auxiliary claims of the formal proof, not steps of the sources.
2. *Lemma A.6, the endpoint products*: \(Z([0,1]_{\rho\nu^x})\times\rho\nu^x\), where
   \(Z([0,1]_{\rho\nu^x})\) has the ascending uniform Jacquet word \((\rho\nu^x,\rho\nu^{x+s_0})\), is
   irreducible (`kpLine_first_isIrreducible`). Its proof counts the \((2,1)\) shuffles
   (`kpSingletonFirst_isIrreducible`) and excludes the single word \((\rho\nu^x,\rho\nu^{x+s_0},\rho\nu^x)\)
   by step 1; this route differs from the proof in Lapid and Mínguez, which passes to the
   contragredient and uses \(\rho\times L([0,1]_\rho)\). The last-member case
   \(Z([0,1]_\rho)\times\rho\nu_\rho\) follows by contragredience
   (`kpSegmentsCommute_of_contragredient`).
3. *The case \([-1,1]\times[0]\) of Lemma A.7* (p. 50 of the preprint): as for the word (A.2) there,
   a Frobenius count (`kpPair_sub_jacquet_count_ge`) shows that every irreducible subrepresentation of
   \(Z(a\,b\,c)\times b\) carries the word \(a\,b\,b\,c\) twice. Where the source counts the cosocle in
   the same way, the formal proof notes that a remaining irreducible quotient would have the single
   word \(b\,a\,b\,c\), excluded through step 1 (`kpLine_middle_isIrreducible`).

## Sources

- E. Lapid and A. Mínguez, *On parabolic induction on inner forms of the general linear group over a non-archimedean local field*, Selecta Math. (N.S.) 22 (2016), 2347–2400, Appendix A. Lemma A.6 (pp. 48–49 of the preprint) and the case \([-1,1]\times[0]\) in the proof of Lemma A.7 (p. 50, the word (A.2)).
- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations of metaplectic covers of the general linear group over a non-archimedean local field*, Representation Theory 27 (2023), 1041–1087. [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659), Proposition 7.2 (p. 1082), Proposition 7.4 and the paragraph after it (p. 1083), and the geometric lemma, Proposition 5.7 (§5.5, p. 1071).
