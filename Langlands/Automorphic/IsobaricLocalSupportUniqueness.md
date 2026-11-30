# Uniqueness of the attached support of isobaric data

The module `Langlands.Automorphic.IsobaricLocalSupportUniqueness` proves
that the local supercuspidal support attached to isobaric data by
`IsobaricData.HasLocalSupercuspidalSupport` is unique.

## Results

- `CuspidalOperatorRealization.IsoClass.nonempty_equiv_of_hasPadicLocalComponent`:
  let `a` be a cuspidal class of rank `r + 1` over the number field `F`,
  `v` a finite place of residue characteristic `p`, and `α` an
  identification of the p-adic field `K` with the completion at `v`. If
  `ρ` and `τ` are irreducible smooth representations of `GL_{r+1}(K)` and
  both are attached to `a` by `HasPadicLocalComponent` at `v` through `α`,
  then `ρ` and `τ` are equivalent. The two global spectral presentations
  (universes `uP`, `uQ`) and the two representation carriers (universes
  `uR`, `uS`) may lie in independent universes.
- `IsobaricData.HasLocalSupercuspidalSupport.eq`: if `s` and `t` are local
  supercuspidal supports of the same isobaric datum `D` at the same finite
  place `v` through the same `α`, then `s = t` as multisets, with
  multiplicities. The presentation universes `uP` and `uQ` of the two
  support relations may differ; the field universe `uK` and the class
  universe `uV` are common to both.

## Proof

*Equivalence of attached components.* Each attachment supplies a cuspidal
realization of class `a`, a spectral presentation of it, and an equivalence
between the presentation's local component at `v`, pulled back along the
group isomorphism `GL_{r+1}(K) ≃ GL_{r+1}(F_v)` induced by `α`, and the
given representation. Irreducibility of `ρ` and `τ` transfers to the two
local components through these equivalences (`isIrreducible_iff_of_equiv`
and `isIrreducible_comp_continuousMulEquiv_iff`). The two realizations have
the same class, so `CuspidalOperatorRealization.isoClass_eq_iff` gives an
equivalence between them, and
`CuspidalSpectralPresentation.nonempty_localComponent_equiv_of_equivalence`
(module `Langlands.Global.Factors.IsobaricFinitePlaceComparison`) gives an
equivalence of their irreducible local components. Its pullback along the
group isomorphism (`SmoothRep.pullbackEquiv`), composed with the two
attachment equivalences, is the required equivalence of `ρ` and `τ`.

*One constituent.* For a single positive-rank cuspidal class attached
twice, the support relations imply irreducibility of both local
components, so the first result makes them equivalent. Transporting the
first support relation along this equivalence
(`PadicField.TopologicalData.IsSupercuspidalSupport.of_iso`),
`glSupercuspidalSupportUniqueness` (uniqueness of supercuspidal support,
Zelevinsky 1980, Proposition 1.10) gives equality of the two multisets of
cuspidal data. Since `supportDatumEquiv` is a bijection between support
labels and positive-rank cuspidal data, the two label multisets are equal.

*Aggregate support.* Each support relation enumerates the constituents of
`D` with multiplicity, by families `Fin k → PositiveRankCuspidalClass F`
and `Fin l → PositiveRankCuspidalClass F` whose multisets both equal `D`.
`Combinatorics.exists_equiv_of_ofFn_multiset_eq` gives a bijection
`e : Fin k ≃ Fin l` that sends each occurrence to an occurrence of the same
class, retaining repeated constituents. The one-constituent case identifies
the matched local supports term by term, and reindexing the sum along `e`
(`Equiv.sum_comp`) gives `s = t`.
