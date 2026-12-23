# Change of Fourier data in ordinary endoscopy

`OrdinaryChangeStatement` fixes the [ordinary geometry](../LieTrace/OrdinaryGeometry.md) of the connected reductive groups $G,G^*,H$ over a characteristic-zero nonarchimedean local field. In particular the rows, the image relation and the function $\Delta$ are fixed. Let $(P,R,Q)$ and $(P',R',Q')$ be two compatible triples of analytic kernels on these groups. Each triple uses one nontrivial unitary additive character. The two characters, invariant forms and group and torus Haar measures may differ.

The assertion has two conclusions.

* The [ordinary comparison](Comparison.md) holds for $P,Q$ if and only if it holds for $P',Q'$. This includes the existence of the finite presentations in that comparison.
* Let $\tau,\sigma$ be the changes of bicharacter on $G,H$ in [the single-group formula](Change.md). For instance $\psi'(B'_G(v,w))=\psi(B_G(v,\tau w))$. On every image pair one has
  $$
  \Delta(\sigma y,\tau x)=
    \frac{\gamma(P')\gamma(Q)}{\gamma(P)\gamma(Q')}\,\Delta(y,x).
  $$

The ratio is oriented so that the unprimed comparison at $(\sigma y,z)$ gives the primed comparison at $(y,z)$. The reverse fibre at $z$ and its multiplicities stay fixed. In each term the first and second Cartans contribute reciprocal changes of density as in `KernelChangeStatement`. Compatibility identifies the corresponding factors across the two groups. The formulation includes rows with empty image fibre and allows more than one stable class in a reverse fibre. The factor identity is required for the function specified by `OrdinaryGeometry`, which presents relative values by existence of diagrams. It is not a general uniqueness assertion for all diagram choices.

This is a formulation of J.-L. Waldspurger, *Le lemme fondamental implique le transfert* (1997), §§3.1–3.2, pp. 162–165, especially (1) on p. 164. It uses the positive quadratic phase of §1.1, p. 154, the sums of §1.2, pp. 154–155, and the compatibility of §2.5, p. 162. The two self-dual Cartan densities are accounted for separately when the Fourier data change.
