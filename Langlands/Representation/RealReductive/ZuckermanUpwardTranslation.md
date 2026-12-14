# Upward translation on the cohomology of lowest Verma modules

The internal abbreviation `lowestVermaGKModule` packages Zuckerman cohomology of the opposite-chamber Verma module as a $(\mathfrak g,K)$-module. Use the same relative subalgebra and the same degree throughout. Suppose the group is connected and of inner type, $\Delta$ is the positive system defined both by a regular element of the compact Cartan and by $\lambda$, and $\lambda-\rho$ is analytically integral.

For an analytically integral $\mu$ and a finite-dimensional factor cyclic on a highest vector of weight $\mu$, `translation_lowestVermaGKModule` identifies translation to the generalized block for $\lambda+\mu$ with the module at $\lambda+\mu$. Analytic integrality makes both forms imaginary. The tensor identity transports the generalized block to cohomology of a tensor product. The central splitting of that tensor product of Lie modules descends to cohomology. The shifted Verma cohomology has the required scalar central character, so the splitting identifies it with the entire generalized block.

For dominant $\mu$, `exists_translation_lowestVermaGKModule` supplies the factor by applying the finite-dimensional highest weight construction in `CompactCartanTranslationFactor`. This argument works in every degree, without requiring the cohomology to be nonzero.
