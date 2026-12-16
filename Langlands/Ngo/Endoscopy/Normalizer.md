# The extended normalizer of the dual torus

Ngô, *Le lemme fondamental pour les algèbres de Lie* (2010), §§1.8–1.9.1, pp. 17–19, uses the full pinned action in the centralizer and the corresponding extended Weyl action. The normalizer description in Ngô, *Fibration de Hitchin et endoscopie* (2006), p. 46, Lemma 10.1 and the preceding discussion, motivates the comparison here. The latter discussion concerns finite-order elements and a monodromy group. The formulation here uses all pinned automorphisms and allows arbitrary complex torus elements.

`ExtendedDual` is the semidirect product of the complex points of the pinned dual group by the based automorphisms of the original datum. Its action uses the actual pinned lift on the dual group. The map `extendedSection` places the torus in the first factor. It is injective by the closed immersion of the pinned torus and the identification of its sections. `extendedNormalizer` normalizes this image, and `extendedCentralizer` centralizes the single image point of $\kappa$.

`DualNormalizerStatement` asks for a surjection from the normalizer to the extended Weyl group $W\rtimes\operatorname{Out}$, with kernel the embedded torus, preserving the outer coordinate and realizing the given action on every torus point by conjugation. In particular the root datum for $W$ is the original one, so the action on the dual torus includes the passage to the cocharacter lattice.

Given such a quotient, `IsDualWeylQuotient.mem_centralizer` rewrites commutation with $\kappa$ as equality under conjugation and cancels the torus embedding. Hence the inverse image of the Weyl stabilizer is the intersection of the normalizer with the full centralizer. Surjectivity gives `IsDualWeylQuotient.image_centralizer` in the other direction.
