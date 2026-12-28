# The commutant criterion for trivial ordinary Weyl kernel

`Induction.RGroupCriterionStatement` assumes `DiscreteParabolicChangeStatement` and `RGroupBasisStatement`. Let $G$ satisfy `IsConnectedRealPoints` and `IsInnerType`, let $P$ have full Levi $M$, and let $\sigma$ be an irreducible unitary discrete series of $M$ with imaginary split exponent $\nu$.

* `FullCommutant P σ ν` holds exactly when `weylKernel P σ ν` consists of the identity coset. The former requires a finite Weyl stabilizer and a basis of the bounded commutant indexed by that stabilizer. The latter tests which cosets admit the identity as a Weyl operator.
* Under `FullCommutant`, for **any** family $Z_v$ of unitary Weyl operators indexed by the stabilizer, there is a commutant basis whose vector at $v$ acts pointwise as $Z_v$.

## Derivation

Waldspurger, *La formule des traces locale tordue*, §1.11, pp. 24–25, defines the quotient by $W_0^G(\sigma)$ and gives the multiplicity space decomposition (2). The basis formulation of this input counts the distinct operator circles. Equality of that count with the size of the Weyl stabilizer amounts to injectivity of the map to circles. Projective multiplication identifies the fiber of the identity circle with the kernel and reduces any collision to this fiber. When the map is bijective, changing a chosen representative in each circle rescales each basis vector by a unit. This explains the criterion used for the elliptic parameters of §2.8, p. 41, and Mœglin–Waldspurger IV.1.2, p. 429.
