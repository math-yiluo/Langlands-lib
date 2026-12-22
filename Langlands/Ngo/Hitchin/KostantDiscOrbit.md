# The disc product for a pinned form

This specializes the gluing and translation construction of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §4.15, p. 84, to the pinned data
of `KostantPicardAction`. It gives a criterion for essential surjectivity
before passing to the quotient.

Fix a split pinning in good characteristic and the outer form, relative Lie
schemes, Kostant pair and centralizer data. Use the same line bundle to twist
the Lie scheme, the Chevalley scheme and the full regular centralizer.

* `lineCharacteristic_affine` uses the affine relative Lie scheme and
  separated Chevalley scheme to deduce affineness of the characteristic map
  before the line twist. The framed local description of a twisted map
  preserves this property.
* `lineRegular_preimage` proves that every field above the twisted regular
  semisimple base is regular. On a neighborhood with a line frame, the
  characteristic map and both opens have the untwisted descriptions. The
  inclusion follows there from `regularSemisimple_le_regular` for the outer
  form.

Take a smooth separated curve over a perfect field, a finite set of closed
points with coordinates, a test algebra and a characteristic parameter.
`lineProductMap` glues the disc modifications of a chosen reference Higgs
pair and translates the result by a global torsor for `lineGroup` pulled
back by the parameter. The target is the whole `lineHiggsFiber`.

`lineRegularAway` requires the parameter to be regular semisimple on the
complement. There `linePairOrbit` uses `lineGerbe` and the open inclusion
to construct the orbit with its compatibility with translation. If every
torsor on each puncture has a section, `lineProductMap_essSurj` follows
from `productMap_essSurj_of_punctures`. The proof obtains the affine and
smooth group hypotheses from reductivity and the centralizer data. It
assumes the reference pair and leaves the diagonal quotient separate.
