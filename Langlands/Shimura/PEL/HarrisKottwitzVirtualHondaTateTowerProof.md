# Detecting homomorphisms by finite flat torsion

`virtualTowerInjection` adapts the method of
`Langlands.AbelianScheme.HomTateInjectiveProof` to the actual tower.
Write a tensor in the kernel as an integral morphism plus p times a tensor,
using `exists_integral_representative`. At level one the second term vanishes
by `PDivisibleGroup.level_nsmul_id_eq_zero`. Thus the original morphism
annihilates the scheme kernel of multiplication by p. The factorization
`IsogenyActionDescent.fac` through this isogeny writes the morphism as p times
another morphism. This step uses no étaleness hypothesis.

After dividing the tensor by p, cancellation on tower morphisms
(`PDivisibleGroup.Hom.pPower_nsmul_injective`) puts the quotient back in the
kernel. Iteration makes every coordinate in a basis obtained using
`homFiniteFreeField` divisible by every power of p. Separation of the p-adic
integers forces each coordinate to vanish.
