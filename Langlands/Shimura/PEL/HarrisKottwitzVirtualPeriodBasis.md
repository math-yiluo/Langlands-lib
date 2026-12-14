# Dieudonné period basis for the virtual Frobenius

For a virtual twist $X$ of positive period $r$ and a finite Dieudonné realization with comparisons as in `VirtualDieudonne.FiniteSource`, write $M$ for the integral Dieudonné module of the associated $p$-divisible group. `VirtualTwist.PeriodBasis` means that each member $b_i$ of a Witt basis satisfies
$$
 F^r(1\otimes b_i)=\pi^*(1\otimes b_i)
$$
in the rational Dieudonné space, with $\pi$ the virtual Frobenius. `VirtualTwist.exists_periodBasis` gives such a basis with the same finite index type as any given basis.

This strengthens the image equality `VirtualDieudonne.FiniteSource.period` using `CrystalPeriod.exists_basis`. Indeed the map $j$ taking $x$ to $1\otimes x$ is injective by flatness, and its range is the integral lattice. The composite $F^r j$ is semilinear for the iterated Witt Frobenius by compatibility of the fraction field automorphism with the Witt ring. The map $\pi^* j$ is linear and injective since the pullback of the inverse rational isomorphism is a left inverse to $\pi^*$. Rewriting the prime-local operator in the image equality by `VirtualTwist.rational_frobeniusP` gives precisely the remaining hypothesis of the basis lemma.
