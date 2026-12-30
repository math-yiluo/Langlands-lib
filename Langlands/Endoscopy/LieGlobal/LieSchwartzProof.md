# Matrix pullback of adelic tests

The proof of `LieSchwartzStatement` first treats a pair of mutually
inverse matrices on adelic rows. The row lengths may have different
index names. Projecting the inverse identities to the mixed archimedean
space and the finite adeles gives linear equivalences in both factors.
On the mixed space the map is a continuous real linear equivalence by
finite dimensionality. On the finite part each matrix acts continuously,
so the map is a homeomorphism.

For a pure tensor use `SchwartzMap.compCLMOfContinuousLinearEquiv` on
the first factor. On the second, composition with the homeomorphism
preserves local constancy and compact support. The identity
`RingHom.map_vecMul` identifies the result with the pullback of the
original test. Span induction gives `schwartz_row_change`.

For `lieSchwartz`, the two coordinate systems over the adeles give
inverse linear equivalences of tuples. Their right multiplication
matrices act on the single rows in `lieRow`, so the preceding result
applies. For the Fourier assertion, first use
`SchwartzBruhatProof.fourierTransform_mem_and_inversion` on the rows
with the usual dot product, then pull back by the adelic image of the
rational Gram matrix. This order realizes precisely `lieFourier`.
