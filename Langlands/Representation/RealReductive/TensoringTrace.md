# Trace of a full slice tensoring projector

`fullSliceLeftAverageCoordinates` maps coordinates in a finite-dimensional
subrepresentation of the compact left regular action to full slice tests.
It evaluates the corresponding weight and applies `fullSliceLeftAverage`.

`integratedOperator_range_fullSliceLeftAverage` uses the orbit span of a finite weight
to realize its averaged test in a finite left compact type. The action on
the orbit span is continuous because the left-translation orbit of each
continuous weight comes from a jointly continuous function on the square of
the compact subgroup. In coordinates the action intertwines with
left translation of the averaged test. The finite left type gives the
ranges required by `operatorTrace_fullSliceEnvelopingTest` in the proof of
`operatorTrace_fullSliceLeftAverage`.

`exists_finiteWeights_chartTail` constructs a sequence of finite weights of
unit mass concentrated near the identity. For an admissible representation
with specified infinitesimal character on its Harish-Chandra module,
`integratedOperator_fullSliceEnvelopingTest_eq_smul` proves that left central
differentiation of a full slice test multiplies the integrated operator by
the prescribed scalar. First average over the maximal compact subgroup with
one of these weights. The image lies in the Harish-Chandra space, where
`integratedOperator_envelopingTest_apply_of_fullSlice` identifies the action.
On a group of inner type the central derivative commutes with the averages.
Strong convergence on each vector then gives the identity without any
unitarity assumption.

`operatorTrace_eq_of_traceClass` takes finite weights from normalized even powers
of a localizing weight. They have unit mass and concentrate near the
identity. Central differentiation commutes with the averages. On both Hilbert
spaces integration of an averaged test is composition with the corresponding
weighted orbit operator. Strong continuity of the trace pairing gives
equality of the two limiting traces under the trace-class hypotheses.
`hasTraceOn_of_traceClass` then uses the regular tensor character to obtain
the trace-class hypothesis and the value on the differentiated test.
