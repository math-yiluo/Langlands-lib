# Elliptic factorization of stable orthogonal parameters

For an orthogonal section $\phi$, an elliptic lift $f$ and a compact torus
cocycle $c$, `Factors` asks for an element of the special orthogonal dual group
conjugating $\phi$ to the composition of $f$ with the elliptic section of $c$.
The equality is in the L-group over every element of the real Weil group.

`factors_iff_full` checks this equality on the orthogonal space. Both sides
project to the same Weil element. Consequently the component factors in their
standard images agree and cancel, so the standard images determine the dual
components. `Factors.image` applies the resulting intertwiner to
`composed_image` from `ProductRealTorusImage`. In particular every such
factorization gives the correct standard class.

For the converse `factors_iff_class` assumes `HasRealTorus`, which includes a
plane of weight zero. The orientation correction of `ProductRealTorusStandard`
then recovers a special orthogonal intertwiner from equality of the standard
classes. `stable_weights` obtains the normal form from admissibility, finite
dual centralizer and stability under the nonidentity component, using
`RealTorusStatement.of_stable` and the real block classification. Independently,
`exists_ellipticLift` applies the discrete discriminant calculation to the
blocks to obtain an injective, outer-equivariant lift.

Thus for a stable admissible section with finite dual centralizer,
`factors_iff_class_of_stable` tests factorization through any given elliptic
lift by equality of general linear classes. If the standard image is the
orthogonal factor of a discrete sum with the specified angular factors,
`factors_iff_spectrum` uses `lift_class_iff` to replace that equality by a
signed placement of the spectrum and a coboundary condition on $c$. This is a
criterion for dual conjugacy. It does not prescribe which signed permutations
are realized by a real Weyl group.
