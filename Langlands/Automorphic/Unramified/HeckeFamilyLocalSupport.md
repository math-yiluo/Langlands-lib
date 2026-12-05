# Local supercuspidal supports of isobaric data with a Hecke family

Module `Langlands.Automorphic.Unramified.HeckeFamilyLocalSupport`, namespace
`Langlands.Automorphic`.

## Recovery from the Euler polynomials

The isobaric datum `IsobaricData.rankOneHeckeData μ` is the multiset of rank-one
cuspidal classes `ofFixedRank (RankOneHecke.cuspidal (μ i)).isoClass` of the Hecke
characters in `μ`.

In `IsobaricData.eq_rankOneHeckeData_of_hasHeckeFamily`, the system supplied by
`D.HasHeckeFamily μ` has the same Euler polynomials as the finite sum of systems
attached to an enumeration of `D`, outside a finite set. Evaluate the Hecke-family
polynomial at the chosen uniformizer, whose valuation is `exp (-1)` by
`CompletionPadic.valued_uniformizerUnit_padicFieldAt`. The rank-one presentations
`RankOneHecke.presentation (μ i)` have the factors `1 - μ_i(ϖ_v) X` by
`RankOneHecke.presentation_eulerPolynomial`. The two finite sums therefore have the
same Euler polynomials at almost all finite places. The fieldwise hypothesis
`Unramified.CuspidalEulerConstituentRecoveryAt K` supplies an index equivalence matching
the cuspidal classes. The private reindexing lemma `map_univ_val_comp_equiv` then gives
`D = rankOneHeckeData μ`. [Constituent recovery](CuspidalSpectralRigidityReduction.md)
[Rank-one presentations](../RankOneHeckeRealization.md)

## Comparison of the local supports

For `e : L ≃+* K` and a finite place `v` of `L`, `arithmeticComap_rankOneHeckeData`
expresses the pullback of `rankOneHeckeData μ` as the multiset of pulled-back rank-one
classes. In `exists_labels_of_hasLocalSupercuspidalSupport_rankOneHeckeData`, the
local components of the pulled-back rank-one presentations are supercuspidal by
`RankOneHecke.presentation_localComponent_isSupercuspidal` and
`CuspidalSpectralPresentation.arithmeticComap_localComponent_isSupercuspidal_iff`.
The private lemma `RankOneHecke.exists_supercuspidalRep_of_localComponent` chooses a
representative `A i` of each such class. It uses `Correspondence.automorphicClassOf_eq_iff`
for the equivalence with the local component and the identity comparison of completions
for the attachment `HasPadicLocalComponent`. Each `A i` has its own singleton support by
`Classification.SegmentSocleDerivativesProof.isSupercuspidalSupport_singleton`. Summing the
singletons gives the multiset of labels `⟨0, [A i]⟩`, which is a support of the datum.
`IsobaricData.HasLocalSupercuspidalSupport.eq` identifies this multiset with any given
support for the same datum and completion comparison. [Support uniqueness](../IsobaricLocalSupportUniqueness.md)

If two families share a support, their label multisets are equal. The private lemma
`exists_equiv_of_map_univ_val_eq` uses `Fin.univ_val_map` and
`Combinatorics.exists_equiv_of_ofFn_multiset_eq` to obtain an equivalence of the index sets
that matches labels with multiplicity. `GeneralLinear.SupercuspidalRep.isoClass_eq_iff`
and `GeneralLinear.SupercuspidalRep.equivOfIso` give equivalences of the matched local
representations. Composing with their attachment equivalences matches the local components
of the pulled-back rank-one presentations. [Finite occurrence matching](../../Combinatorics/FiniteOccurrenceMatching.md)

`RankOneHecke.presentation_localFactor_apply` evaluates the local action on the rank-one
factor as `g ↦ χ_v(det g)`, using `HeckeCharacter.finiteLocalDeterminant_eq_finiteComponent_det`.
`RankOneHecke.scalar_eq_of_localComponent_equiv` transfers an equivalence of local components
to the local factors by `localComponentEquiv`. When the actions are scalar, intertwining on
a nonzero vector equates the scalars after any given precomposition. For the pulled-back
rank-one factors the actions are composed with the local group isomorphism induced by `e`.
`RankOneHecke.finiteComponent_eq_of_arithmeticComap_localComponent_equiv` uses surjectivity of
this isomorphism, the precomposition, and `Matrix.GeneralLinearGroup.det_surjective` to
compare the local characters at `finitePlaceEquiv e.symm v`. Thus
`IsobaricData.sameFiniteComponentsAt_of_hasLocalSupercuspidalSupport`, using identity
precomposition, obtains `HeckeFamily.SameFiniteComponentsAt` at that place.

## Sources

- H. Jacquet and J. Shalika, *On Euler products and the classification of automorphic forms
  II*, Amer. J. Math. 103 (1981), Theorem (4.4) (printed p. 809, PDF p. 34). Its numerical
  recovery of constituents from Euler factors is the fieldwise hypothesis
  `Unramified.CuspidalEulerConstituentRecoveryAt`. Source ID `jacquet-shalika-1981-euler-ii`,
  SHA-256 `4d3f68841a558631a1624482d497665c2b52059bb9e0b7333948b8d1610b57d8`.
  [Cuspidal spectral rigidity](CuspidalSpectralRigidityProof.md)
- A. V. Zelevinsky, *Induced representations of reductive p-adic groups II*, Ann. Sci. ENS
  (1980), Proposition 1.10 (printed p. 174, PDF p. 11). The aggregate support comparison uses
  the local uniqueness theorem `glSupercuspidalSupportUniqueness` through
  `HasLocalSupercuspidalSupport.eq`. Source ID `zelevinsky-1980-induced-ii`, SHA-256
  `663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`.
- The comparison of rank-one local actions uses `RankOneHecke.presentation_localComponent_isSupercuspidal`
  and `HeckeCharacter.finiteLocalDeterminant_eq_finiteComponent_det`.
  [Rank-one Hecke realizations](../RankOneHeckeRealization.md),
  [local determinant characters](../LocalDeterminantCharacter.md)
