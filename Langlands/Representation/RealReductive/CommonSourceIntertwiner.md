# A bounded intertwiner from a common Hilbert source

In `exists_intertwiner_of_common_source`, two admissible unitary representations
$\pi$ and $\sigma$ receive continuous injective intertwiners $f,j$ from a nonzero
Hilbert representation $\tau$. The conclusion is a nonzero continuous intertwiner
from $\pi$ to $\sigma$. Neither map from $\tau$ needs to have closed range.

## Proof

This is a variant of the graph argument in `HarishChandraHilbertEmbedding`.
The direct sum is admissible and unitary. On Harish-Chandra spaces take the
image $U$ of `pairedHilbertMap`, the map $x\mapsto(fx,jx)$. This image is
stable under the compact group and the complex Lie algebra. Thus its closure
$W$ in the direct sum is group invariant, and its intersection with the
Harish-Chandra space is exactly $U$ by admissibility.

Let $Q$ be orthogonal projection onto $W$. It commutes with the group, so the
second coordinate of $Q(a,0)$ defines an intertwiner. By density choose a
nonzero Harish-Chandra vector $x$ in $\tau$. The vector $Q(fx,0)$ is a
Harish-Chandra vector by equivariance and continuity, hence equals $(fy,jy)$
for some $y$. If the intertwiner were zero, injectivity of $j$ would give
$y=0$. Then $(fx,0)$ would be orthogonal to $(fx,jx)$, forcing $fx=0$ and
contradicting injectivity of $f$.

## Imaginary induction

`exists_intertwiner_of_imaginary_basic` applies this argument to normalized
inductions of basic data with purely imaginary exponents for an inner type
group. The inducing coefficients are irreducible and unitary, giving
admissibility of the inductions. The imaginary exponents give unitarity.
In particular, this handles the common source in
`ImaginaryCuspidalDisjointnessStatement`. Identifying the inducing data from a
nonzero intertwiner is a separate assertion.
