# A common local supercuspidal support for two cuspidal classes

Module `Langlands.Automorphic.CuspidalCommonLocalSupport`.

Let `S`, `S'` be cuspidal realizations of `GL_(r+1)` over a number field and `P`, `P'` spectral
presentations of them whose local components at a finite place `v` are equivalent. These
components need not be irreducible: a presentation controls its local components only outside
the exceptional set of its unramified data. The module shows that the one-constituent isobaric
data of `S` and of `S'` nevertheless have a common local supercuspidal support at `v`, and how
local components behave under pullback of presentations along a ring isomorphism of number
fields.

## Isotypic parts (namespace `Langlands.CompactSplitting`)

`isotypicPart ρ τ` is the sum of the images of all intertwiners from `ρ` to `τ`.

- `nonempty_equiv_of_isotypicPart_eq_top_of_nontrivial`: if a nonzero representation `τ` is
  entirely of the irreducible type `ρ` and entirely of the irreducible type `σ`, then `ρ ≅ σ`.
  A nonzero intertwiner `ρ → τ` is injective, and pulling the `σ`-isotypic part back along it
  (`isotypicPart_comap_of_injective`) shows that `ρ` is `σ`-isotypic, hence equivalent to `σ`
  (`nonempty_equiv_of_isotypicPart_eq_top`).
- `isotypicPart_eq_top_of_injective_of_eq_top`: a representation embedding into one entirely of
  an irreducible type is entirely of that type.

## Irreducible local types (namespace `Langlands.Automorphic`)

- `OperatorRealization.isotypicPart_eq_top_of_injective`: if an irreducible local
  representation embeds into the local representation at `v` of an irreducible realization,
  that local representation is entirely of its type
  (`OperatorRealization.isotypicPart_eq_top_of_ne_bot`).
- `CuspidalSpectralPresentation.nonempty_localComponent_equiv_of_equiv`: if presentations
  `P`, `P'` of `S`, `S'` have equivalent components at `v`, then irreducible components at `v`
  of any presentations `Q` of `S` and `Q'` of `S'` are equivalent. The local representation of
  `S` at `v` is `Q_v`-isotypic, so the component of `P`, which embeds into it, is
  `Q_v`-isotypic; likewise the component of `P'` is `Q'_v`-isotypic. Transporting along the
  equivalence of the two components, the nonzero component of `P'` is both `Q_v`- and
  `Q'_v`-isotypic, whence `Q_v ≅ Q'_v`.
- `IsobaricData.exists_common_hasLocalSupercuspidalSupport_ofCuspidal`: under the same
  hypothesis, `IsobaricData.ofCuspidal (ofFixedRank S.isoClass)` and
  `IsobaricData.ofCuspidal (ofFixedRank S'.isoClass)` have a common local supercuspidal support
  at `v`, over the completion `padicFieldAt v hp` identified with itself, attached through
  presentations with factors in any universe. The presentations `Q`, `Q'` are taken irreducible
  and admissible at every place (`cuspidalAllLocalIrreduciblePresentationExistence`); a
  supercuspidal support of the universe lift of `Q_v`
  (`Aubert.SupportGrading.exists_isSupercuspidalSupport`, Zelevinsky's existence of the
  support), expressed as labels by `(IsobaricData.supportDatumEquiv K).symm`, serves for both
  classes because `Q'_v ≅ Q_v`. Here `K` is the completion at `v`. The attachments of the
  local component are moved to the required presentation universe by
  `HasPadicLocalComponent.changeUniverse`.
- `CuspidalSpectralPresentation.arithmeticComap_localComponent_equiv_of_equiv`: for a ring
  isomorphism `e : K ≃+* L` and a finite place `v` of `K`, the pulled-back presentations
  `P.arithmeticComap e` and `P'.arithmeticComap e` have equivalent components at `v` when `P`
  and `P'` have equivalent components at `finitePlaceEquiv e.symm v`. The local factor of a
  pulled-back presentation is the original factor composed with the induced isomorphism of local
  general linear groups (by definition), and every local component is equivalent to its local
  factor (`localComponentEquiv`).

## Sources

A. V. Zelevinsky, *Induced representations of reductive p-adic groups II*, Ann. Sci. ENS
(1980), Proposition 1.10 (printed p. 174, PDF p. 11), gives existence of the supercuspidal
support of an irreducible representation. Source ID `zelevinsky-1980-induced-ii`, SHA-256
`663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`.

The presentation input `cuspidalAllLocalIrreduciblePresentationExistence` uses Flath's
tensor-product theorem on an irreducible admissible finite slice, as in Getz–Hahn,
*An Introduction to Automorphic Representations* (2024), Theorem 5.7.1, Lemma 6.3.6 and
Theorem 6.3.7. [Irreducible local presentations](CuspidalAllLocalIrreduciblePresentationProof.md)

The comparison of the two presentations uses `OperatorRealization.isotypicPart_eq_top_of_ne_bot`
to relate their irreducible local components to the common isotypic part at `v`.
