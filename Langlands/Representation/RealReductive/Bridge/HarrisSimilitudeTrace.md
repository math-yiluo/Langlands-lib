# Tempered traces on the Harris norm-one slice

`harrisSimilitudeTracePullback` sends a function on generic tests to its
composition with `harrisSimilitudeTestFunction`.
`mem_normOneTemperedTraceFunctions_of_hasTraceOn` compares the trace family in
`HarrisTemperedOrbitalHaarScaling` with trace values computed in the linear
real reductive realization of the Harris similitude group.

The proof restricts the inverse test character to the positive real scalars by
the scalar homomorphism into the centre. Temperedness gives unitarity on the
norm-one group, so `centralCharacterOfUnitaryOnNormOne_spec` supplies the full
central character and its prescribed values on the positive scalars.
`harrisSimilitudeTestFunction` keeps the underlying complex-valued function.
The change of variables in `hasTraceOn_map_normOneZeroGroupEquiv_iff` then
identifies each trace on the zero group with its norm-one trace at the
original Haar slice measure.
