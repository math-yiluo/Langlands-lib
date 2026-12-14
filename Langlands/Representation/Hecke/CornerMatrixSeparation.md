# Separation by bounded matrices at a compact open level

`LevelCorner.squareMass` integrates the squared complex norm of a Haar corner element. The convolution $a a^*$ evaluated at the identity equals this real number viewed in the complex field. Thus $a a^*=0$ forces $a=0$, since the squared norm is continuous, compactly supported, and has strictly positive integral if nonzero anywhere.

For a two-sided inversion-invariant Haar measure the corner is a star ring. The preceding argument implies that a self-adjoint nilpotent vanishes. Take a power of two at least as large as a nilpotence exponent and repeatedly halve the exponent, using self-adjointness of each power.

`LevelCorner.matrixSeparation` assumes a common rank bound $d$ for the simple corner modules and second countability of the group. Suppose all matrix representations of the level algebra through size $d$ kill an element. Via `LevelCorner.algEquiv` all such representations of the Haar corner kill its image $a$, hence also $a a^*$. By `SimpleModuleRankBound.mem_jacobson` this product lies in the Jacobson radical. The corner has countable dimension by the normalized level equivalence and `level_rank_le_aleph0`. Therefore `isNilpotent_of_mem_jacobson` from `CountableResolvent` applies over the complex numbers. The self-adjoint product vanishes, and then so does the original element.

Finally `exists_separatingLevel` uses compact open bi-invariance of a Schwartz–Bruhat test and surjectivity of the corner comparison. If a rank bound is available at each level, this realizes any test at a separating level.
