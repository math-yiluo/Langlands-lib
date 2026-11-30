# Continued signed c-factors regular on a dense set of unitary twists

The operator \(c_{P'|P}(s,\omega)\) of Waldspurger V.1 (printed pp. 288–289) is built from two
standard intertwining integrals. In the Library these are the two signed c-factors of
`RationalWeakExpansionCFamily`. The positive factor has cocharacter \(\zeta'\) and inducing
representation \(\pi\). The negative factor has cocharacter \(-\zeta'\) and inducing
representation the smooth dual \(\check\pi\), evaluated at the inverse parameter. Waldspurger's
Proposition IV.2.2(ii) (printed p. 284, proof p. 285) says that the rational operator
\(J_{P'|P}\) is regular at every \(G\)-regular square-integrable \(\pi\). This module does not
prove that. It defines regularity of a continued factor at one parameter and proves the weaker
statement that both signed factors are regular on a dense open set of unitary twists. That
statement uses only the denominator of an actual continuation of each factor: the continuation
data in the first projection of `pairContinuationWithPolesOfOpenSubset`.

## Definitions

- `FactorRegularAt hG hi hν I I' hζ n hn α hα K hK hPK B z`: some `ContinuedPair` of the
  auxiliary standard integral of the factor is regular at the auxiliary parameter
  `rationalUnramifiedParameterHomeomorph (factorParameterIso … α hα).symm z`. Here regular
  means that the parameter lies in the pair's `regularRegion`, the locus where the denominator
  of its continuation does not vanish. The pair type is the one that
  `cFactorContinuedIntertwiner` and `cFactorContinuedJacquetHom` take. It has squared-modulus
  data, starting region and continuation for the two parabolics of the auxiliary cocharacter
  and the conjugate representation `conjugateRep … B`. Here `K` is a compact open subgroup of
  \(G(F)\) and `hPK` says that `K` is an Iwasawa complement of the standard minimal parabolic.
- `CFactorRegularAt hG hi hν I I' hζ hζ' n hn K hK hPK π z`, for an irreducible admissible
  representation `π` of \(M(F)\) and a unitary unramified character `z` of \(M(F)\). Write
  \(x\) for its parameter on the scheme Levi,
  `(unramifiedCharactersHomeomorph (leviRationalPointHomeomorph i ν I) ν₀).symm ⟨z.val, _⟩`.
  The definition says that the positive factor (`ζ'`, `outerCentralizer_pos`, `π.obj`) is
  regular at \(x\) and that the negative factor (`-ζ'`, `outerCentralizer_neg`,
  `π.obj.contragredient`) is regular at \(x^{-1}\).

## Results

- `RationalOperatorContinuationData.denominator_ne_zero`: a continuation on a nonempty set has
  a nonzero denominator. If the denominator were zero, the field `denominator_nonzero` would
  fail at a point of the set.
- `factorContinuedPair`: let \(U\) be a nonempty open set of parameters inside the convergence
  region `cFactorConvergenceRegion`, and let `B` be irreducible and admissible. The continued
  pair of the factor has starting region the image of \(U\) under the auxiliary parameter
  homeomorphism. Its continuation is the first projection of
  `pairContinuationWithPolesOfOpenSubset`, a `PairContinuation` whose denominator does not
  vanish on the starting region. The second projection, a factored
  `RationalOperatorPolePresentation`, is not used. The construction takes a split component
  `sc` of the scheme Levi and the squared-modulus compatibility obtained from the supplied
  `CentralSplitTorusCharacterStatement`. The image of \(U\) is open and nonempty, and it lies in
  the full convergence domain by `cFactorConvergenceRegion_eq`. The conjugate representation is
  irreducible and admissible because `B` is.
- `exists_factorRegularAt_of_ne_zero`: under the same hypotheses there is a nonzero regular
  function `b` on the unramified characters of the scheme Levi such that the factor is regular
  wherever `b` does not vanish. The function is the denominator of the continuation of
  `factorContinuedPair`, pulled back by `rationalUnramifiedRegularFunctionsEquiv`. It is
  nonzero because its evaluation is nonzero at every point of the nonempty starting region.
- `cFactorInterior_subset_pos`, `cFactorInterior_subset_neg`: the interior of the joint domain
  `cDomain` lies in the convergence region of the positive factor. Its inverse lies in that of
  the negative factor, by `cFactorDualConvergence`.
- `cFactorRegularParameter_eq`: the parameter \(x\) of `z` is the unitary character
  `unitaryToUnramified` of the scheme Levi corresponding to `z` under
  `standardLeviUnitaryCharacterHomeomorph`.
- `exists_cFactorRegularLocus`: take the supplied `CentralSplitTorusCharacterStatement`, a split
  component `sc` of the scheme Levi, the compact Iwasawa data `K`, `hK`, `hPK`, and an
  irreducible admissible `π`. Suppose the joint domain has nonempty interior. Then there is a
  set \(S\) of parameters with `IsDenseOpenUnitaryRegion` such that both signed factors are
  regular at every unitary twist whose parameter lies in \(S\). Take \(S\) to be the
  intersection of the nonvanishing loci of the two denominators, the second composed with
  inversion (`unramifiedRegularInversion`). The smooth dual is irreducible and admissible
  because `π` is. The set is dense open on the unitary characters by
  `isDenseOpenUnitaryRegion_nonzero` and `IsDenseOpenUnitaryRegion.inter`.
- `exists_dense_cFactorRegularAt`: the same hypotheses give an open dense set of unitary
  twists `z` with `CFactorRegularAt … z`.
- `exists_dense_cFactorRegularAt_forall`: fix Weyl representatives `R`. Under the same
  hypotheses, if for every Weyl index `s` the joint domain of `R.normalizer s` has nonempty
  interior, one open dense set of unitary twists consists of points at which `CFactorRegularAt`
  holds for every `s`. The proof uses `isDenseOpenUnitaryRegion_biInter` over the finite Weyl
  index set.

The interior hypotheses are not proved here. `cDomainInteriorNonempty` supplies them when `π`
is square integrable modulo the split center \(C_M\), for the Borel quotient \(M(F)/C_M\) with a
Haar measure, `K` is the special maximal compact subgroup, and `K` is an Iwasawa complement of
the standard minimal parabolic.

## Provenance

This is a derived replacement for Waldspurger, Proposition IV.2.2(ii) (printed p. 284, proof
p. 285). Section V.1 (printed p. 289) uses that result for the regularity of
\(c_{P'|P}(s,\cdot)\) at \(G\)-regular points of the unitary orbit. Waldspurger's proof reduces to
maximal parabolics by IV.1 (12) and (14). It then uses multiplicity one in the Jacquet module
(III.7.3) and Frobenius reciprocity. None of this is used here. The module uses only the
rational continuation of the standard integral, Théorème IV.1.1 (printed p. 278). Its proof
constructs a nonzero clearing polynomial \(b\) (printed pp. 281–282), and the continuation is
regular wherever its denominator does not vanish (the definition of rationality in IV.1,
printed pp. 276–277). A nonzero regular function does not vanish on a dense open set of unitary
characters. The density gives regularity on a dense set of unitary twists. It does not give
regularity at a prescribed regular point. [Waldspurger, *La formule de Plancherel pour les
groupes p-adiques* (2003)](https://doi.org/10.1017/S1474748003000082)
