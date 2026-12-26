# Proof of the comparison of proper spectral terms

The theorem `adelicProperComparison` proves
`AdelicProperComparisonStatement`, the cancellation of the proper Levi
terms in Mœglin–Waldspurger, *Stabilisation de la formule des traces
(tordue)*, vol. II, X.5.8, pp. 1217–1218 (on a test with zero stable
orbital integrals, for the proper family) and X.5.11, p. 1219 (under
spectral induction, for the full family), in the form described in
`AdelicProperComparison.md`. It uses the theorems
`adelicLeviComparison` (module `AdelicLeviComparisonProof`), which proves
`AdelicLeviComparisonStatement`, and `spectralTripletDescent` (module
`SpectralTripletsProof`), which proves `SpectralTripletDescentStatement`.

## The descended sum at one label

Fix a proper Levi datum `P`, values `C : P.Values s` and a label `l`.
`AdelicProperLevi.Values.contribution_eq` splits the sum over the entries
`P.Entry = ↥(P.family.E V) ⊕ Extra t` defining `C.contribution l`:

* For an endoscopic datum `j ∈ E(V)` the private lemma `inl_term` shows
  that restriction to the source pairs mapping to the label commutes with
  the central sum: on a matching pair `restrictValues` keeps every term,
  which gives `C.endoscopic` by its definition; on any other pair every
  summand and the restricted value vanish. Summing with the weights of
  the family gives `P.family.weightedEndoscopic l.1 l.2 C.endoscopic`,
  after reindexing the finite sum over `E(V)` by its members.
* An extra entry has coefficient `1` and the one-point source type
  `Unit`, so it contributes the identity Levi correction
  `C.correction x l`.

Hence `C.contribution l` is the weighted endoscopic sum plus
`∑ x : Extra t, C.correction x l`.

## Ordinary equals contribution

`AdelicProperLevi.Values.ordinary_eq` applies `adelicLeviComparison` to
the family, norms, coefficient `P.d`, inputs, semi-finiteness and
admissible level carried by `P`, the label, the weighted character
`C.invariant l` and the endoscopic values `C.endoscopic`, using the X.4.9
comparison `C.Comparison` at `l`.

* In the inner case (X.5.8), `Inner.proper` gives `t = true`, so
  `Extra t` has exactly one element and the correction sum is the single
  correction. With `t = true`, the field `P.exhausts` gives
  `P.family.Exhausts true`, so the stable clause of
  `adelicLeviComparison` identifies the difference of `C.ordinary l` and
  the weighted endoscopic sum with the evaluation of `C.invariant l` on
  the stable part `P.stablePart A l`. By `Inner.subtract` this evaluation
  minus the correction is the stable weighted evaluation, which vanishes
  by `Inner.vanishes` and lower stability `Inner.lower`. Therefore
  `C.ordinary l` equals the weighted endoscopic sum plus the correction.
* Under spectral induction (X.5.10, X.5.11), `t = false`, so `Extra t` is
  empty and the correction sum is zero. The projected coefficients equal
  `P.family.atPair` at every label, and the last clause of
  `adelicLeviComparison` identifies `C.ordinary l` with the weighted
  endoscopic sum.

## Summation over labels and Levis

The main theorem first obtains `ordinary_eq` at every proper Levi `m` and
label from `E.LocalComparison` and the chosen case. It then applies
`spectralTripletDescent` to the triplet presentation `E.T`, the weights
`E.weights`, the expansions `E.expands` of the terms `(E.C m).terms`, and
the nonrelevant vanishing in `E.LocalComparison`. This gives, for each
Levi, a `HasSum` of the label contributions and the identity
$\sum_j z_j\,\mathrm{proper}(j) = \sum_m |W(M)|^{-1}\sum_l
\mathrm{contribution}_m(l)$. Substituting the pointwise equality of
`ordinary` and `contribution` into each `HasSum` gives summability of
`(E.C m).ordinary`, and substituting it into each `tsum` gives
`E.invariant = ∑ j, z j * E.endoscopic j`.
