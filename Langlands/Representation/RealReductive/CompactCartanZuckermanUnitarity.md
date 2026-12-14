# The compact Cartan signature criterion

`HasVermaSignatureProduct` expresses a condition on an integer function of real Cartan weights. Multiplying its formal series by the compact factors $1+e^\alpha$ must give the partition series for the noncompact positive roots shifted by $\lambda+\rho$. The definition uses backward translations of coefficients, so it needs no completion of a character ring.

`pairedEuler_verma_eq` proves the numerical comparison of `ZuckermanSignatureCriterion` with equality under this condition. It pulls both products back along the complexification equivalence for Cartan weights. On the dimension side the lowest Verma weight formula counts partitions by all positive roots. The backward differences remove precisely the compact roots by `ZuckermanSignatureCancellation`. The hypothesis gives the same answer on the signature side, and the forward factors agree.

`verma_weight_orthogonal` derives orthogonality for an invariant Hermitian form when the parameter is imaginary. The occurring weights are the lowest weight plus sums of positive roots and are therefore imaginary. Invariance under the real Cartan forces vectors of different weights to pair to zero.

`lowestVerma_unitarizable_of_signature` combines these facts with the opposite compact root basis and compact weight bases for connected groups. It applies the abstract middle cohomology criterion assuming concentration for every finite dimensional compact coefficient, the signature product, and positive subspace dimension bounds for both signs of the form on each weight space. These assumptions remain to be verified in applications. The criterion is derived internally from the relative cohomology pairing and the Verma partition formula.
