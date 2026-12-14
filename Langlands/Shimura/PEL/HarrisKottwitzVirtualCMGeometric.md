# The geometric action of the CM field

Fix a `VirtualCMModel` over a discrete valuation ring with finite residue field $F$, and a field extension $k/F$. The variety `geometric` is the special fibre over $k$. The action `geometricAction` extends the action of the integers of the CM field $M$ on the special fibre to a rational action of $M$ and then changes the base to $k$. The integral formula follows from compatibility of rational base change with ordinary morphisms. Relative dimension is preserved under both changes of base.

The model factors $g^s$ as $\pi t$ and specifies $|F|=p^b$ and an exponent $d>0$. Its power identity becomes an equality between the action of $\pi$ raised to $bd$ and the base change of field Frobenius raised to $rsd$. This follows by applying the two endomorphism ring maps to the given integral identity.

When $k$ is an algebraic closure of $F$ of characteristic $p$, `tateRange` compares this source to a virtual twist of positive period $r$ with faithful $M$-action containing the centre and sending $g$ to virtual Frobenius. At every invertible prime, the Tate intertwiners of the two actions of $\pi$ lie in the range of the extended rational homomorphism map. This specializes `CMFrobeniusPowerFactor.intertwiners_le_range` using the power identity and the prime-to-$p$ denominator for the inverse of $t$.
