# Reflected adjunction on fixed section spaces

For a group with a compact open subgroup $K$, let $A$ be the Levi height,
$d$ a direction fixed by complex conjugation, and $\pi$ a smooth inducing
representation with an invariant positive form. Write $\tau_z$ for the
unramified twist by the parameter $zd$. This is the compact realization of
an adjunction step for the common-Levi factorization in AGIKMS v3,
§1.7 and §§2.1–2.3. It precedes the scalar identities in Arthur,
§2.3, pp. 82–83, (2.3.8)–(2.3.10) and Proposition 2.3.1.

`PairedIntegrals` witnesses absolute convergence and measured exchange
coordinates for two specified intertwiners in opposite directions.
`IsCompactEmbedding` requires the inner products of images to be compact
integrals of the section pairings. Only the fiber at zero needs this
identification in `PairedIntegrals.pairing`.

The proof conjugates the exponential defining the character of $\tau_z$.
Its product with the character of $\tau_{-\bar z}$ is one. The height
condition on the compact parabolic intersection gives an open subgroup
in each kernel. `RadicalExchange.pairing` thus applies to the flat
extensions of the two sections at the reflected parameters. On $K$,
evaluation of a flat extension agrees with that of its initial value.
Evaluation of the transported operator agrees there with evaluation of
the original intertwiner on that extension. These identities yield
`SameLeviFamily.GalleryProducts.Pairing` at $z$. This result is pointwise
on the reflected convergence locus and makes no assertion about how
large that locus is.
