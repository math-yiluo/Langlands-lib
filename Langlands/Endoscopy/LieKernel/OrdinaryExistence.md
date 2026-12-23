# Compatible Fourier kernels for ordinary endoscopy

Fix a characteristic-zero nonarchimedean local field $F$, an algebraic closure $K$, connected reductive groups $G,S,H$ and an [ordinary endoscopic context](../LieTrace/OrdinaryGeometry.md) over these fields. Here $S$ is the quasi-split inner form and $H$ is the endoscopic group. Choose a unitary additive character and independently prescribe Haar measures on the three groups of rational points.

`OrdinaryExistenceStatement` asks for three [analytic kernels](Analysis.md) with these exact ambient measures satisfying `OrdinaryContext.Compatible`. Thus the identifications of regular Cartans induced by the inner twist from $G$ to $S$ must preserve the restricted forms and match the torus measures. The same conditions hold for each admissible image from $H$ to $S$, including an image with no lift to $G$. The statement specifies the self-dual exponential normalization on every regular centralizer of each group.

## Derivation

J.-L. Waldspurger, *Le lemme fondamental implique le transfert* (1997), §1.1 pp. 153–154, §2.2 pp. 159–160 and §2.5 p. 162 give the kernel conventions, Cartan identifications and compatibility. The intended construction starts with an invariant form on $S$, transports it through the inner twist and uses the map of pinned tori to prescribe a matching form on $H$. The [self-dual choice of orbital measures](OrbitMeasures.md) makes matching of pairings imply matching of measures, since a linear isometry preserves the self-dual normalization. [Existence of each kernel](Existence.md) then applies to the chosen measures. The assertion imposes no identity on transfer factors or values of the three kernels.
