# The affine equivalence and root filtrations of a rescaled apartment

The module `Admissible/ScalarExtension/Rescale` defines the rescaled
apartment data `KPApartmentData.rescale D c hc` for \(c>0\). Its class
is the image of the class of `D` under `RootFunctionFamily.rescale c`,
which multiplies each finite root value by \(c\) and fixes \(\infty\).
Its scalar order is \(c\omega\). The point map is
`KPApartmentData.rescalePoint`, and that module proves it injective
and equivariant for the normalizer. This module builds on that
construction.

`rescalePoint_surjective` holds because the rescaled class is by
definition an image: every rescaled point is the rescaling of a point
of the original class. `rescalePoint_vadd` shows that translation by
\(v\) becomes translation by \(c\,v\). On a representative \(w\) of
\(v\) this is the published identity `RootFunctionFamily.rescale_vadd`.
`rescaleAffineEquiv` combines these facts into an affine equivalence
from the apartment of `D` to the rescaled apartment. Its underlying
map is `rescalePoint` and its linear part is multiplication by \(c\).
It also commutes with the normalizer action.

`filtration_rescalePoint` says that the rescaled filtration at the
image of \(x\), character \(a\) and depth \(cr\) equals the original
filtration at \(x\), \(a\) and depth \(r\). Membership in either
filtration means lying in the root group and satisfying one weak
inequality between the depth and the root value. Multiplying both
sides by \(c>0\) preserves this inequality, and it holds trivially
when the value is \(\infty\). The proof unfolds the rescaled value with
`RootFunctionFamily.rescale_apply_eq_map`.
`RescaleApartmentFiltrationStatement` states the identity for all
apartment data, and `rescaleApartmentFiltration` proves it.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §6.1,
Definition 6.1.2, Lemma 6.1.6, and the normalizer action in (6.1.8)
give the axioms and translation conventions used here. The registered
source is `kaletha-prasad-2023-bruhat-tits-new-approach` with SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
The filtration identity and the affine equivalence are derived
directly from those conventions.
