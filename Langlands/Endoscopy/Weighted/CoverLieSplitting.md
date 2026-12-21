# The derived Lie summand in characteristic zero

`CoverDifferential.complement` gives the generic splitting used in
Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.4,
pp. 144–145. It follows from the Lie algebra of the derived group and the
characteristic zero reductivity theorem. Write $H\to D\to G$ for the simply
connected cover followed by the inclusion of the derived group, and $f$ for
the composite differential.

`bijective` uses a positive exponent of the finite central kernel of $H\to D$.
A tangent in the kernel of the differential is a kernel point on dual
numbers, so multiplication by the exponent annihilates it. It vanishes in
characteristic zero. The equality of Lie dimensions for an isogeny now gives
surjectivity. The inclusion of $D$ is injective on tangents, hence $f$ is
injective. In `properties`, the commutator of a constant lift of $g$ with a
tangent point of $X$ represents $\operatorname{Ad}(g)X-X$. It belongs to the
Lie algebra of $D$ and therefore to the image of $f$.

For `lie_mem`, replace $g$ by a point reducing to the identity over the dual
numbers and extend the other tangent to that coefficient ring. The
commutator again gives a tangent in the derived subgroup. Extracting the
infinitesimal coefficient in finite tangent coordinates gives a tangent
in $D$ over the ground field. The adjoint differential identifies this
coefficient with the bracket. Thus the image of $f$ contains the Lie derived
ideal. This ideal and the centre span the Lie algebra because its radical is
central. Finally, if $fY$ is central then injectivity implies that $Y$ is
central in the Lie algebra of $H$. Its centre lies in its zero radical by
semisimplicity. This proves disjointness and completes the splitting.
