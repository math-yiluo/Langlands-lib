# Ordinary change of parabolic for discrete series

`Induction.DiscreteParabolicChangeStatement` states two analytic inputs to the construction of a twisted operator. It assumes `R.IsConnectedRealPoints` and `R.IsInnerType`. Here connectedness concerns the underlying algebraic group. The group of real points may be disconnected.

Take a parabolic pair $P$ with full Levi $M$. `DiscreteData P σ ν` requires a unitary irreducible discrete series of $M$ and an imaginary exponent satisfying
$$
\sigma(\exp Y)x=e^{\nu(Y)}x
\quad (Y\in\mathfrak a_M).
$$
Induction uses the restriction to the zero Levi together with this exponent.

* On some line $\nu+it\xi$ the normalized induction is unitary and irreducible arbitrarily close to $t=0$. The point $0$ itself is allowed.
* For every $Q$ with the same full Levi, `sameLevi` uses the subgroup equality to read $\sigma$ on the Levi of $Q$. Given its imaginary exponent there, there exists a unitary intertwiner **from $Q$ to $P$**. For every real linear functional on the ambient algebra, one can shift both exponents by $it$ times its restrictions. There are unitary intertwiners for all these shifts tending strongly to the given operator at zero in the compact pictures.

This is a derived formulation of the ordinary intertwining theory used in Waldspurger, *La formule des traces locale tordue*, §§1.10–1.11, pp. 22–25, and §2.8, p. 41. See also Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue* I, IV.1.2, p. 429. For the first assertion the expected argument chooses a direction outside the fixed spaces of the nonidentity relative Weyl elements. Each such element can then stabilize the split exponent at most once along the line. Trivial stabilizer implies irreducibility by the commutant description in §1.11(2). For the second assertion the normalized operators are unitary on imaginary parameters. Continuity of their $K$-finite matrix coefficients gives weak continuity by density, hence strong continuity by preservation of norms.

This file states the two conclusions without proving them. It imposes no simultaneous choice of phase for different pairs of parabolics.
