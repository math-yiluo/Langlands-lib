# Attached local components: supports of singletons and supercuspidality

Module `Langlands.Automorphic.PadicLocalComponentSupport`. It collects facts about the
attachment relation `CuspidalOperatorRealization.IsoClass.HasPadicLocalComponent` (an actual
local component of a presentation of a representative, after identifying a supplied p-adic
field with the completion) and the local support relation
`IsobaricData.HasLocalSupercuspidalSupport` of `Langlands.Automorphic.IsobaricLocalSupport`.

## Labels of cuspidal data (namespace `Langlands.Correspondence`)

- `supercuspidalSupportLabel K d`: a cuspidal datum `d` over the canonical topological data of
  a p-adic field `K` has positive rank `k + 1`; the label is the pair `⟨k, d.cls⟩`.
- `supercuspidalSupportDatum_supercuspidalSupportLabel`: `supercuspidalSupportDatum` inverts
  it, and `map_supercuspidalSupportDatum_map_supercuspidalSupportLabel` is the same for
  multisets. This lets a support produced in terms of cuspidal data be read as the multiset of
  labels used by `HasLocalSupercuspidalSupport`.

## Local realizations (namespace `Langlands.Automorphic.LocalRealization`)

- `isSupercuspidal_of_canonical`: an irreducible local realization at `v` whose representation
  is supercuspidal (`GeneralLinear.IsSupercuspidal`) for the canonical topology of the p-adic
  package `CompletionPadic.padicField v` is supercuspidal (`LocalRealization.IsSupercuspidal`).
- `IsSupercuspidal.canonical`: the converse direction for the representation.

Both pass through `LocalRealization.isSupercuspidal_iff_representation` and the equality of the
completion topology with the canonical topology (`CompletionPadic.completion_topology_eq`).

## Attached components (namespace `CuspidalOperatorRealization.IsoClass`)

- `hasPadicLocalComponent_universeLift`: for a presentation `P` of a representative `S`, the
  universe lift (`SmoothRep.universeLift`) of the component of `P` at `v` is an attached local
  component of `S.isoClass` at `v` over `padicField v` with the identity identification. The
  field transport along the identity is the identity of the general linear group
  (`Matrix.GeneralLinearGroup.map_id`), and the universe lift is equivalent to the original
  representation (`SmoothRep.universeLiftEquiv`).
- `isSupercuspidal_of_hasPadicLocalComponent`: if some presentation `P` of `T` has a
  supercuspidal component at `v`, every irreducible attached local component `ρ` of
  `T.isoClass` at `v`, over any p-adic field `K` identified with the completion by `α`, is
  supercuspidal. Proof: the attachment gives a presentation `P'` of a representative `T'` and
  an equivalence of `ρ` with the component of `P'` at `v` pulled back along the entrywise
  transport `GeneralLinear.fieldEquiv` of `α`. That component is irreducible
  (`isIrreducible_comp_continuousMulEquiv_iff`). Transported to `T`
  (`CuspidalSpectralPresentation.transport`, which keeps the local classes), it is equivalent
  to the component of `P` at `v`, since two irreducible local components of presentations of
  one realization are equivalent (`CuspidalSpectralPresentation.nonempty_localComponent_equiv`).
  Supercuspidality passes along these equivalences (`GeneralLinear.isSupercuspidal_of_equiv`)
  and along the field transport (`GeneralLinear.isSupercuspidal_comp_fieldEquiv`).

## Supports of singleton data (namespace `IsobaricData`)

- `HasLocalSupercuspidalSupport.exists_ofCuspidal`: a local supercuspidal support `s` of the
  datum of a single cuspidal class `c` is the support of one attached local component `ρ` of
  `c`: the enumeration of constituents in the definition has one member.
- `exists_hasLocalSupercuspidalSupport_ofCuspidal`: let `S` be a representative with some
  spectral presentation. Then there are a presentation `Q` of `S`, with factors in any
  prescribed universe, whose local components are irreducible and admissible at every finite
  place, and a supercuspidal support `s` of the universe lift of the component of `Q` at `v`,
  such that the datum of the class of `S` has the local support `s` (read as labels) at `v`
  over `padicField v` with the identity identification. Proof:
  `cuspidalAllLocalIrreduciblePresentationExistence` gives a presentation irreducible and
  admissible at every place, `CuspidalSpectralPresentation.exists_small` moves it to the
  prescribed universe, `Aubert.SupportGrading.exists_isSupercuspidalSupport` gives the support
  of the (irreducible) lifted component, and `hasPadicLocalComponent_universeLift` attaches
  that component.

## Sources

The support relation is Zelevinsky's supercuspidal support, A. V. Zelevinsky, *Induced
representations of reductive p-adic groups II*, Ann. Sci. ENS (1980), Proposition 1.10 (printed
p. 174, PDF p. 11). Source ID `zelevinsky-1980-induced-ii`, SHA-256
`663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`. The existence lemma
uses an irreducible component to apply the support theorem.

The presentation input `cuspidalAllLocalIrreduciblePresentationExistence` uses Flath's
tensor-product theorem on an irreducible admissible finite slice, as in Getz–Hahn,
*An Introduction to Automorphic Representations* (2024), Theorem 5.7.1, Lemma 6.3.6 and
Theorem 6.3.7. [Irreducible local presentations](CuspidalAllLocalIrreduciblePresentationProof.md)
