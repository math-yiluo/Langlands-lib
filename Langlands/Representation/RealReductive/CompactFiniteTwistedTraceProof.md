# Proof of integrated twisted trace for a test of finite left translation span

`compactFiniteIntegratedOperator` forms the finite-dimensional span of the test's
left translates in `C(H, ℂ)`. Its elements have compact support because the
generators do and the span uses finite linear combinations. The translation
action has continuous matrix entries in a basis of that span.

For each Hilbert vector `x`, integration against the orbit of `x` maps the
translation span into the Hilbert space. Left invariance of the measure makes
this map a `K`-intertwiner. The range of the integrated operator for the original
test lies in the image of evaluation on the test from the finite-dimensional
space of those intertwiners. Each output vector is compact-finite because its
orbit lies in the image of the corresponding intertwiner from the translation
span. In `compactFiniteTwistedTrace`, the integrated action composed with the
twist factors through its finite-dimensional range, giving the required
trace-class operator.
