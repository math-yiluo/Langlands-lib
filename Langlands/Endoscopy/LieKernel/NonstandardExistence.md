# Compatible Fourier kernels for nonstandard triples

Fix a [Levi triple](../Nonstandard/Triple.md) over a characteristic-zero nonarchimedean local field, two arbitrary ambient group Haar measures $dg,dh$, and one unitary additive character $\psi$. `NonstandardExistenceStatement` asks for kernels $P,Q$ with those exact ambient measures satisfying [`NonstandardCompatible`](Analysis.md). The fields and the algebraic closure are in `Type` as in [nonstandard Lie algebra transfer](../Nonstandard/TripleTransfer.md).

In particular both kernels must satisfy `Kernel.IsKernel`. For every regular geometric toral point $X$ and every pair of rational realizations of $X$ and its image there must be a centralizer identification induced by the triple. It must identify the restricted forms and match the torus Haar measures through the exponential. The statement additionally requires the self-dual additive Cartan measures themselves to match the chosen torus Haar measures locally, on **all** regular orbits of both groups. The ambient measures can be chosen independently of these normalizations.

## Origin

The root and centralizer correspondence and the local measure convention come from J.-L. Waldspurger, *L’endoscopie tordue n’est pas si tordue* (2006 manuscript), §1.7 pp. 13–15 and §3.10 p. 39. The Fourier kernels and compatibility of forms use *Le lemme fondamental implique le transfert* (1997), §1.1 pp. 153–154 and §2.5 p. 162.

The existence assertion combines several ingredients. On the geometric Cartans one can transport a Weyl and Galois invariant form along the toral isomorphism. Extending compatible forms to the two Lie algebras permits the [self-dual choice of orbit measures](OrbitMeasures.md), since an isometry carries one self-dual measure to the other. [Existence of the individual kernels](Existence.md) then concerns each group separately. The assertion contains no comparison identity for their values.
