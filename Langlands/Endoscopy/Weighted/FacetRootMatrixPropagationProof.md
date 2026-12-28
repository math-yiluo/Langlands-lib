# Propagating the normalized root matrices

`rootMatrixPropagation` proves `RootMatrixPropagationStatement`. For a pair of matrices over the separable closure $K$ and the algebraic closure $\Omega$ of the residue field, call an integral matrix giving the pair by inclusion and reduction a common matrix.

Commutators of common matrices are common matrices for the corresponding commutators. Scaling the integral matrix scales its two images by the corresponding field elements. In particular one can multiply by any integer and divide by any integer nonzero in $\Omega$, since such an integer represents a unit of the local ring $O$.

## The negative simple vectors

Let $a$ be a simple root and $b$ its negative. Let $P$ be the common matrix of the positive vector and $M$ the integral matrix representing the negative line. By hypothesis the two negative vectors have matrix images $cM_K$ and $dM_\Omega$. Put $T=PM-MP$. The matrices $cT_K$ and $dT_\Omega$ have a common integral matrix $U$. Indeed, by `exists_bracket_normalized_opposite` they are the images of one integer multiple of the corresponding coroot vectors. The residue matrix is nonzero because the integer is nonzero in $\Omega$, `SplitChart.corootVector_ne_zero` applies under the characteristic bound, and $Z$ is injective.

`CommonMatrix.recover` chooses an entry of $T$ nonzero modulo the maximal ideal. This entry is a unit, so the quotient of the corresponding entry of $U$ by it lies in $O$. Its images are exactly $c$ and $d$. Multiplying $M$ by this quotient gives the desired common matrix for $b$.

## Adding roots

For $a+b=e$, `exists_bracket_normalized` gives one integer $q$ such that the bracket of the vectors at $a,b$ is $q$ times the vector at $e$ on both sides. To show $q$ is nonzero in $\Omega$, the proof transfers the opposite bracket relations to the raw vectors of the split pinning. These relations and the lower bound of five from `five_le_of_good` give nonvanishing of the raw bracket by `SplitChart.raw_lie_ne_zero`. The base change equivalence therefore gives nonvanishing on the split chart. Taking the commutator of common matrices at $a,b$ and dividing by $q$ produces a common matrix at $e$.

Finally, `RootPairing.Base.induction_add` on the pinning of the generic chart applies to the property that a root and its negative both have common matrices. Negation exchanges the two assertions. Addition uses the preceding argument twice, once for each sign. The Levi coordinate equivalence transports these operations to the given root subset.
