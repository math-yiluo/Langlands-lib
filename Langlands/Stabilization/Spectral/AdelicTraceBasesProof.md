# Proof of the comparison for a fixed adelic part

`adelicTraceBases` proves `AdelicTraceBasesStatement` of the module
`Langlands.Stabilization.Spectral.AdelicTraceBases`, the conditional
three-basis comparison from Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, volume II, X.5.4, pp. 1209–1211. The proof uses three
results proved in other modules: `adelicTestTypes` (module
`AdelicTestTypesProof`, proving `AdelicTestTypesStatement`),
`TraceBasis.change_basis` (module `TraceBasisProof`, proving
`TraceBasis.ChangeStatement`) and `TraceBasis.orthogonal_change` (module
`OrthogonalTraceBasisProof`, proving `TraceBasis.OrthogonalStatement`).

## Restriction to the label set

The indicator defining `part` is nonzero exactly on the intersection of
the label set with the support of the coefficients (`part_ne`). At each
displayed type the visible projected support is therefore the image of the
visible support on the subtype under the injective inclusion. This gives the
equivalence of finiteness. The trace identity follows by writing the subtype
sum as a sum of an indicator on the full index set (`tsum_subtype`). Both
assertions are `label_projection`, which needs no basis data.

## Every test has displayed types

`exists_displayedTypes` applies the second assertion of `adelicTestTypes` to
obtain two global compact representations, for the left and the right
translates, whose type spans contain a given test. Restrict each
representation along the inclusion of the displayed subgroup into the full
compact subgroup (`restrictType`). Every intertwiner for the original action
remains an intertwiner after restriction, so the restricted type spans still
contain the test (`restrict_span`). Consequently the typewise trace identity
of `TraceBasis.change_basis` holds on every adelic test. The private lemma
`expansions` records this: it keeps both directions of `change_basis` and
replaces the type hypothesis on the test by the existence of a displayed type.

## The two coordinate changes

For the first coordinate change each set of source blocks is contained in
a singleton by block compatibility (`same_blocks`), in both directions. For
the second, `TraceBasis.orthogonal_change` supplies the finite trace
relation `Represents` for `coordinates P Q`, the orbit blocks on both sides
and the finiteness of their source sets in both directions. Apply
`expansions` to each change. This gives the four `Expansion` assertions.

On the given part, `FiniteAtLabel` at the fixed pair of labels provides
finiteness of the restricted coefficients by the subtype calculation of
`label_projection`. The first change then gives standard coordinates that
are finite on every type, and the second change gives endoscopic coordinates
with the same property. Composing the two trace identities with the trace
identity of `label_projection` gives the trace formula on every test.
Composing the two inverse identities gives the recovery of the restricted
coefficients.

## Label criterion

For the last assertion `orthogonal_change` transfers finiteness at a fixed
type and label from the first orthogonal basis to the second. In either
basis the private lemma `label_criterion` applies. If the visible support
at a type is finite, its image under the label map is finite. Conversely the
visible support is contained in the union of the visible fibres over its
image, a finite union of finite sets when this image is finite.
