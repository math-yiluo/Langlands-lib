# One compression for the traces of a family of measures

To compare ordinary characters with height integrals as in Arthur,
*A stable trace formula I*, §3, pp. 38–39 and §6, pp. 88–89, one needs
to integrate over translates of a height kernel. These measures can be
singular on the level group. This lemma handles all the measures at once.

Fix a subgroup $K$, a continuous compactly supported test with finite
left $K$-orbit span and a unitary class whose restriction satisfies the
stated admissibility condition. `LeftInvariant` asks only for invariance
under left translation by $K$. Measures must also be finite on compact
sets. The intended subgroup is compact.

For each vector and each such measure, integrating the translates of
the test defines an intertwiner from the same orbit span. The proof of
equivariance uses the measure-preserving translation by an element of
$K$. Admissibility makes the space of intertwiners finite dimensional.
Evaluating it at the original test gives a single finite-dimensional
space containing all operator images (`common_image`).

Compress to that space and use the trace in an orthonormal basis. After
moving each inner product inside the integral, `common_trace` obtains
one continuous compactly supported scalar function whose integral against
each measure is the corresponding trace. Finally `triple_finite` proves
that convolution twice on the right with respect to Haar measure
preserves the finite orbit condition by mapping the original orbit span
linearly onto a space containing all the new translates.
