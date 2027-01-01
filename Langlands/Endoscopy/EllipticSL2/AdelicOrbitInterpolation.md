# Orbital interpolation on adelic SL₂

Fix a number field \(K\), presentations of its quadratic extensions, a
`TraceIndex` and `OrbitalData` for a chosen adelic volume. `AdelicOrbit.Index`
indexes the adelic conjugacy classes over all nonsplit rational traces.
`AdelicOrbit.orbit` maps a left coset to \(g^{-1}\gamma g\), using the chosen
adelic representative of that index. `quotient` uses exactly the corresponding
quotient measure from the orbital data. The integral of the pullback is
`OrbitalData.value` by `value_eq`.

`AdelicOrbit.exists_test_iff` characterizes the image of continuous compactly
supported tests whose nonzero locus lies in an open subset of the adelic
group. A table occurs precisely when it has finite support and each orbit
with a nonzero entry meets that open subset. `exists_test` permits any
finitely supported table on the entire index set. `exists_trace` extends a
finite table on one nonsplit trace by zero to all the other nonsplit traces.
The zero assertion concerns orbital integrals. There is no condition on
singular or split traces, and no requirement of smoothness.

These statements apply `ClosedOrbits.exists_test_iff` to the geometry of
`Langlands.Stabilization.Elliptic`. The theorem `strongIndex` identifies the
trace indices with strongly regular elliptic stable classes. The closedness
theorem `regularAdelicOrbitClosed` and
`isClosedEmbedding_twistedOrbitFunction_id` give closed embeddings of the
quotients. An adelic conjugacy class determines the geometric class by
the injectivity in `rationalImage`, and hence the trace by `TraceIndex.cl`.
This gives separation. Applying `regularOrbitFiniteness` to a compact
neighborhood gives local finiteness, using the same injectivity to pull back
the finite set of adelic classes. Finally, compatibility of the quotient
measures gives regularity and positivity on nonempty opens via
`IsCompatible.isOpenPosMeasure`. No additional choice of measure enters
the normalization of the interpolating tests.
