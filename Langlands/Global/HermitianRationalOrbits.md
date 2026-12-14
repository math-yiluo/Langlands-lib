# Rational orbits of Hermitian triples

`rationalFrameFiberEquiv` groups nonzero points of the diagonal lattice by their Hermitian values. The level is symmetric by `framePair_swap`, and the inverse parametrization uses `frameLatticeEquiv` to recover the rational triple. Its value determines the level uniquely.

For coefficient $a$ the representative at level $a$ is $(1,0,0)$. At every other level $i$ it is $(0,1,i/2)$, whose value is $i$ by symmetry. Thus for an invertible coefficient the representative at level zero is $(0,1,0)$.

Assume every nonzero algebra element is invertible and the coefficient is a unit. By `exists_frameUnitary`, for each point $x$ on a level one can choose a unitary transformation $r_x$ taking it to the representative $v$. The group `frameStabilizer` fixes $v$. For any unitary $g$, the product $g r_x^{-1}$ lies in that stabilizer exactly when $x=g^{-1}v$. This proves `existsUnique_frameTransport` and gives representatives for the quotient by left multiplication by the stabilizer. `existsUnique_frameTransport_map` transfers the same criterion along any injective group homomorphism.
