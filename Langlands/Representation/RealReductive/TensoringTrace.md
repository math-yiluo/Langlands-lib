# Trace of a full slice tensoring projector

`fullSliceLeftAverageCoordinates` maps coordinates in a finite-dimensional
subrepresentation of the compact left regular action to full slice tests.
It evaluates the corresponding weight and applies `fullSliceLeftAverage`.

`operatorTrace_fullSliceLeftAverage` uses the orbit span of a finite weight
to realize its averaged test in a finite left compact type. The action on
the orbit span is continuous because the left-translation orbit of each
continuous weight comes from a jointly continuous function on the square of
the compact subgroup. In coordinates the action intertwines with
left translation of the averaged test. The finite left type gives the
ranges required by `operatorTrace_fullSliceEnvelopingTest`.

`hasTraceOn_of_traceClass` takes finite weights from normalized even powers
of a localizing weight. They have unit mass and concentrate near the
identity. Central differentiation commutes with the averages. On both Hilbert
spaces integration of an averaged test is composition with the corresponding
weighted orbit operator. The original tensor operator is trace class by the
tensor character formula, and trace class of the original image operator is
a hypothesis. Strong continuity of the trace pairing gives equality of the
two limiting traces. The regular tensor character evaluates the trace on
the differentiated test.
