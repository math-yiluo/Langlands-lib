# Compact-finite functionals on a Hilbert GL block

The [Hilbert parameter predicates](ArchimedeanGLFactorParameters.md)
use infinitesimal equivalence with a function model. To compare
coefficients on a standard module with coefficients on the Hilbert
space, one needs to represent certain functionals on the quotient.
This is a step in testing temperedness of the GL factors of the Levi
data in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
[§§1.7 and 2.5](https://arxiv.org/abs/2410.13504).

For a block $b$ and a Hilbert representation $\pi$ of
$\mathrm{GL}_n(F)$, `BlockEmbedding` is an injective linear map $T$
from the compact-finite block to the Hilbert space with smooth,
compact-finite image. It intertwines the compact action and the
derivatives for real Lie algebra elements. Inverting the isomorphism
in `IsInfinitesimallyEquivalent` and including its image in the Hilbert
space gives such a map.

Suppose that $\pi$ is unitary and the compact action on the block is
admissible. The conjugate-linear map `BlockEmbedding.pairing` sends
$x$ to $v\mapsto\langle Tx,Tv\rangle$. It is equivariant by unitarity.
Every vector in its image has finite-dimensional orbit span because the
image of a finite-dimensional orbit span under a conjugate-linear map
is finite-dimensional. The image separates points by positive definiteness
and injectivity. The compact action has continuous coefficients, and
admissibility gives finite-dimensional isotypic components. Thus
[`KFiniteDual.mem_of_separating`](../../Representation/KFiniteDual.md)
shows that the pairing represents **every compact-finite functional**
on the block, as asserted in `BlockEmbedding.exists_inner`.

For a surjective compact intertwiner $p$ onto the block, let $l$ be a
compact-finite functional on its domain killing $\ker p$. Choose a linear
section $\sigma$. Then $(l\circ\sigma)\circ p=l$, and the injective
equivariant pullback on duals reflects compact finiteness.
`BlockEmbedding.exists_inner_of_quotient` applies the preceding result
to $l\circ\sigma$ to obtain $l(v)=\langle Tx,T(pv)\rangle$.
This descent uses the same argument as
[matrix coefficient transfer for real standard modules](../../Representation/Archimedean/RealLanglandsDominanceTransfer.md).
