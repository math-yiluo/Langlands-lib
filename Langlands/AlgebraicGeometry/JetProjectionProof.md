# Truncation of affine jet schemes

`Langlands.AffineJet.jetProjection` proves `JetProjectionStatement` from
`Langlands.AlgebraicGeometry.AffineArc`. For any field $k$, finite coordinate
set $J$ and $M \le N$, the projection from length $N$ to length $M$ is flat,
acts on points over field extensions by truncation, and preserves the
codimension of every set of scheme points under inverse image.

## Coordinates and points

Write $i$ for the inclusion $J \times \mathrm{Fin}(M) \to J \times
\mathrm{Fin}(N)$ and $A$ for the ring of polynomials over $k$ in the shorter
list of coordinates. Let $I$ be the complement of the image of $i$.
The lemma `rename_factor` identifies the ring map `MvPolynomial.rename i`
with the constant inclusion $A \to A[X_j \mid j \in I]$ followed by a ring
isomorphism. It uses `MvPolynomial.sumAlgEquiv` and `MvPolynomial.renameEquiv`
and checks the factorization on constants and variables. The polynomial
algebra is free over $A$, so the inclusion is flat. Composing with the
isomorphism preserves flatness, and `Flat.SpecMap_iff` gives scheme flatness.

A point given by coefficients $z$ over a field extension is the kernel of
evaluation. Contracting this ideal along the coordinate inclusion gives
the kernel for $z \circ i$ by `MvPolynomial.eval₂Hom_rename`. These are
exactly the coefficients `project h z`.

## Heights and infima

Set $B = A[X_j \mid j \in I]$. For a prime $p$ of $A$, `extend_C` identifies
$pB$ with the kernel of coefficient reduction to $(A/p)[X_j \mid j \in I]$
using `MvPolynomial.ker_map`. This makes $pB$ prime. Its contraction is $p$
by the constant coefficient test. Both rings are Noetherian since $J$ is
finite. Flatness gives going down, so
`Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown` gives

$$
\operatorname{ht}(pB) = \operatorname{ht}(p) +
\operatorname{ht}_{B/pB}(0) = \operatorname{ht}(p).
$$

The ring isomorphism in the factorization transports these three properties
to the actual coordinate map. The lemma `codim_spec` then compares the
infima defining `schemeCodim`, using `idealHeight_eq_coheight` on each
spectrum. Every prime in the given locus has its extended prime in the
inverse image with the same height. Conversely, every prime in the inverse
image contains the extension of its contraction, so its height is at least
that of its image. The two inequalities apply to arbitrary sets, including
the empty set, whose infimum is $\top$.
