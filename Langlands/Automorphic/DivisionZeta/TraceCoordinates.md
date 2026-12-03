# Reduced-trace coordinates on the adelic algebra

Let `A` be a finite-dimensional central simple algebra over a number field `F`,
and set `B = AdelicAlgebra F A`. In the scalar basis `b = Module.finBasis F A`,
`traceGram F A` has entries `Trd(b i * b j)`. Cyclicity of reduced trace follows
from `algebraMap_reducedTraceLinear` and cyclicity of matrix trace in the finite
Galois splitting chart. The same identity holds after extension to `B` by
induction on tensors.

Suppose `A` is a division algebra. A row in the left kernel of the Gram matrix
corresponds to an element `x` with `Trd(x * y) = 0` for every `y`. If `x` is
nonzero, taking `y = x⁻¹` gives `Trd(1) = reducedDegree F A`, which is positive
as a natural number and nonzero in `F`. Thus the rational Gram matrix is a unit.
`adelicTraceGram` is its image in the adelic general linear group.

`adelicReducedTrace_mul` expands the two arguments in the scalar-extended basis.
Writing `row(y)` for `rowCoordinates F A y` and `C` for `adelicTraceGram`, it
identifies `Trd(y * x)` with the row dot product of `row(x)` and `row(y) * C`.
`rowHomeomorph` realizes the defining induced topology of the adelic algebra.
The measure in `additiveMeasure` is the pushforward of the row measure along
its inverse. Changing variables along that measurable embedding gives
`fourier_eq_row`, with the row transform evaluated at `row(y) * C`.

The coordinate construction implements the identification of an algebra with
its dual by reduced trace used by A. Weil, *Basic Number Theory*, 2nd ed. (1973),
Chapter XI §1, printed p. 202 (PDF p. 219). The retained source is
`weil-1973-basic-number-theory`, SHA-256
`32fff78f8ccc5d6378907941e26746c34e20fc3adf5096508844cfe8a301e33b`.
