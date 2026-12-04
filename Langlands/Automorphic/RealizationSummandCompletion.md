# The band completion and the positive-quotient class map

The comparison of quotient measures in `RealizationSummandBandMeasure` writes the
pushforward of the band measure as a positive scalar times quotient Haar measure.
`bandPullback_classMap` identifies the pullback of a cuspidal form class with its band
class. The inner product therefore becomes the band inner product when the class
map is multiplied by the square root of the measure ratio. The scaled map extends
to `completionEmbedding`, a linear isometry on the Hilbert completion. Its range
is the closure of the unscaled form classes, since the scalar is nonzero.

The construction `adelicCompletion` describes the action through translated band
classes. Pairing against the band pullback of an arbitrary quotient vector yields
the same coefficient as quotient right translation, with the scaling supplied by
the measure ratio. `completionEmbedding_intertwines` uses this coefficient
identity on the dense image of the forms and extends it by continuity.
