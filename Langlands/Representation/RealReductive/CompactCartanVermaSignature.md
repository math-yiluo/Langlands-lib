# Weight signatures and unitarity from concentration

`HasSignedVermaForm` asks for a normalized invariant Hermitian form on the lowest Verma module whose restriction to every weight space has the prescribed inertia. At weight $\chi$ the signature is the sum over partitions of $\chi-(\lambda+\rho)$ into positive roots of $(-1)$ raised to the number of compact parts, counted with multiplicity.

For a compact Cartan and an imaginary strictly dominant parameter, `hasSignedVermaForm` proves this formula. It uses the deformation $\mu(t)=(1+t^2)^2\lambda$. The deformed parameters are imaginary and dominant, so normalized invariant forms exist and are injective by simplicity. Distinct weight spaces are orthogonal and span the module, so `verma_weight_nondegenerate` shows that each restriction is nondegenerate.

Fix the shift $\delta$ from the lowest weight. The partition formula gives the common dimension of the spaces of weight $\mu(t)+\rho+\delta$. Scaled words of this shift span them. The operator identities of `CompactCartanGramDeformation` and `GramOperators.partition_inertia` now give the signature at zero. The choice of forms along the ray requires no prior continuity assumption on their coefficients.

For a connected group, `lowestVerma_unitarizable_of_concentration` combines this internal signature calculation with the signed partition identity and `lowestVerma_unitarizable_of_signature`. The remaining hypothesis is vanishing of the relative cohomology with each finite-dimensional compact test module in every degree other than the number of compact positive roots.
