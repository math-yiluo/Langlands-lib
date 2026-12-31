# A compact highest weight in every nonzero unitary subrepresentation

Use the diagonal Cartan coordinates of `DiagonalParameter` with the
complexified compact Lie algebra as smaller algebra. Assume both Cartans
are split, compact conjugation preserves the smaller Cartan, and the regular
direction $Y$ is negated by this conjugation. Let a unitary representation
have a scalar infinitesimal character on its Harish-Chandra module with
parameter $\Lambda$ on the ambient Cartan. Suppose $\Lambda$ has imaginary
values at $(h,-h)$ whenever compact conjugation negates $h$.

`DiagonalCartan.exists_highest_of_embedding` gives a compact highest vector
for $Y$ in the Harish-Chandra module of each nonzero isometrically embedded
subrepresentation. Its weight $\mu$ satisfies

$$
N(\mu) \le N(\Lambda|_{\mathrm{diag}}).
$$

As in `VoganUnitaryEstimate`, the intertwining isometry transfers unitarity
and the scalar infinitesimal character to the subrepresentation. Density of
its Harish-Chandra space gives a nonzero module. Local finiteness of the
compact action gives a lowest shifted weight by `CorootDescent`. The
anti-diagonal hypothesis gives equal real factor values at compact coroots
by `DiagonalRestriction`, so `lowest_le` from `DiagonalCorootNorm` bounds
that weight. The estimate allows the inducing weight to lie on chamber walls.
