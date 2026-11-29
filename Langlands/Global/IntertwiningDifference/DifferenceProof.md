# The difference operator of Bernstein–Lapid §8.5

`intertwiningConstantTermDifference_of` proves `IntertwiningConstantTermDifferenceStatement` from
three statements of the Library, taken as hypotheses:

- `EisensteinConstantTermStatement`, the Library form of the constant-term formula of J. Bernstein
  and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer. Math. Soc. 37
  (2024), §6.10, (6.17), p. 208, whose proof there generalizes the computation of
  Mœglin–Waldspurger, *Spectral decomposition and Eisenstein series* (1995), II.1.7;
- `ConstantTermSplitComponentFinitenessStatement`, the finite dimensionality of the span of the
  translates of constant terms of automorphic forms under the positive split component (the
  Library documentation of this statement refers to Bernstein–Lapid §6.2, (6.3), and
  Mœglin–Waldspurger I.3.2);
- `FinitePlaceGroupPoints.ParabolicIwasawaStatement`, the existence of local Iwasawa compact
  subgroups at the finite places.

The conclusion is the difference-operator statement extracted from Bernstein–Lapid §8.5,
pp. 224–225. The Library theorem `intertwiningWeakMeromorphicContinuation_of_difference` takes
this statement and `EisensteinMeromorphicContinuationStatement` as hypotheses and deduces
`IntertwiningWeakMeromorphicContinuationStatement`.

## Proof

Let the data of `IntertwiningConstantTermDifferenceStatement` be given: the root presentation `r`
of `P` with maximal split torus `i = r.data.i` and generic cocharacter `ν = r.data.ν`, the
parabolic `Q` with rational Levi `l' : M' → Q`, the Weyl conjugation `(w, c)`, the maximal compact
subgroup `K` with Iwasawa coverage for `P` and `Q` (`IsIwasawaCompact p K`: `K` is compact and
`P(𝔸) K = G(𝔸)`, and likewise for `q`), and the automorphic function `φ`.

1. *Standardizing the target.* By `parabolicLeviStandardConjugatingPoint` (applied with the
   Library theorems `parabolicDynamic`, `dynamicGeometricUnipotentRadical`,
   `smoothMaximalSplitTorusConjugacy` and `relativeRootSystem`) there are a rational point `s` of
   `G` and a set `J'` of simple roots such that the images of `q ≫ Int(s)` and `l' ≫ q ≫ Int(s)`
   are `standardParabolic i ν J'` and `standardLevi i ν J'`. The Library theorem
   `intertwiningConjugateTarget` gives the Weyl conjugation `(s w, c)` to the target
   `q ≫ Int(s)`, the Iwasawa coverage of `K` for it, and the comparison of the operators for
   `(Q, w)` and `(s Q s⁻¹, s w)`; `eisensteinConjugateParabolicHeight` gives the comparison of the
   height powers.
2. *A normalizing representative.* By `IsWeylConjugation.exists_mul_levi_mem_normalizerPoints`
   (module `WeylRepresentative`) there is a rational point `z` of `M` such that `n = s w z` lies
   in `normalizerPoints i`. By `intertwiningRightLeviRepresentative`, `(n, c ≫ Int_M(z)⁻¹)` is a
   Weyl conjugation with the same Weyl parameter map and the same operator as `(s w, c)`.
3. *An auxiliary compact.* By `exists_iwasawaCompact_infinite_eq` (module `GoodCompact`), using
   the hypothesis at the finite places, there is a maximal compact subgroup `L` with the same
   infinite projection as `K` and Iwasawa coverage for the minimal standard parabolic
   `Standard.parabolicHom i ν ∅`. Since the minimal standard parabolic is contained in `P` and in
   the standard conjugate of `Q` (`standardParabolicOrder`), `L` has Iwasawa coverage for both
   (`IsIwasawaCompact.of_range_le`). No further property of `L` is used. In particular the
   property that `M(𝔸) ∩ K` is a maximal compact subgroup of `M(𝔸)`, which Bernstein–Lapid §2.1,
   p. 190, record for their maximal compact subgroup in good position, is not used for `L`.
4. *The standard case.* `exists_difference_of_standard` (module `StandardCase`), applied to `L`,
   to the standard conjugate of `Q` and to the representative `n`, gives the conclusion for `L`
   simultaneously for every finite family of functions automorphic for the infinite part of `L`,
   with the point `t` in the image of the conjugate of `Q(𝔸)`. Then
   `DifferenceConclusion.of_compactChange` (module `CompactChange`) gives `DifferenceConclusion`
   for `K`, `φ`, the standard conjugate of `Q` and the representative `n`.
5. *Back to the given data.* By step 2 the operator and the Weyl parameter for `n` are those for
   `s w`, so `DifferenceConclusion` holds for the representative `s w` with the same point,
   polynomial and roots. Finally `DifferenceConclusion.of_conjugate_target` (module `Conclusion`)
   gives it for `Q` and `w`; its three compatibility hypotheses are the left `G(F)`-invariance of
   the Eisenstein series (`eisensteinSeries_leftRationalInvariant`) and the two comparisons of
   step 1. `DifferenceConclusion` for `Q`, `w`, `K`, `φ` is the conclusion of the statement.
