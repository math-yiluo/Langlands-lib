# The multiplicity trace of a fixed class

`Langlands.Endoscopy.TwistedDiscrete.FixedTraceStatement` states a Hilbert space calculation for the automorphic action of C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1, printed pp. 1203–1206 (`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`). The multiplicity calculation is derived here from their covariance on p. 1204. The page distinguishes this action from the additional terms formed with intertwining operators for proper Levi subgroups on pp. 1204–1205.

Let $\pi$ act unitarily on a complex Hilbert space $H$. For a measure $\mu$ on the group assume almost everywhere strong measurability of the orbit maps and take $f\in L^1(\mu)$. Write $X=\int f(g)\pi(g)\,d\mu(g)$ for `integratedIsometricAction`, with the integral taken on each vector. Let $W\subset H$ be closed, nonzero, invariant and topologically irreducible with restricted action $\rho$. Let $E\subset H$ be closed. The multiplicity space

$$M=\operatorname{Hom}_G^{\mathrm{bdd}}(W,E)$$

is `L2Factorization.intertwiners`, implemented as bounded intertwiners into $H$ with range in $E$. Assume $M$ is finite dimensional and its values span a dense subspace of $E$. Thus $W$ serves as a model and need not be contained in $E$.

Let $X_W=P_W X\iota_W$ be the compression to $W$. Take any finite-dimensional $S\subset W$ containing its image and write $\tau(L)=\operatorname{tr}_S(X_W L|_S)$. This computes a finite-rank trace even if $W$ is infinite dimensional. No stability of $S$ under $L$ is required.

For a group automorphism $\theta$ and a circle character $\omega$, take unitary operators $U$ on $H$ and $A$ on $W$ with $U(E)\subset E$ and

$$\pi(\theta g)U=\omega(g)U\pi(g),\qquad \rho(\theta g)A=\omega(g)A\rho(g).$$

The first relation comes from putting the chart coordinate at the identity in the two-sided action of X.5.1. Existence of $A$ expresses fixedness of the model class. The statement asserts that $D=P_E XU\iota_E$ is trace class and that an endomorphism $B$ of $M$ exists with

$$ B(T)=UTA^{-1},\qquad \operatorname{tr}(D)=\tau(A)\operatorname{tr}_M(B). $$

The motivation is evaluation $w\otimes T\mapsto T(w)$. The two covariance laws cancel the character in $B(T)$, and the test acts on the first factor. The finite image then allows a trace computation through $S\otimes M$.

For any nonzero complex $c$, the statement also gives $(c^{-1}B)(T)(cAw)=U(Tw)$ and the same trace product with $cA,c^{-1}B$. This scalar identity includes changes of phase. A normalization of the extension, such as the trivial action on spherical vectors outside the chosen places on p. 1205, must be supplied separately. The identity twist gives the ordinary trace $\tau(1)\dim M$ on $E$ and trace class of the compression of $X$. The determinant factor in the selected distribution on p. 1206 is external to this calculation. The statement makes no spectral exhaustion claim and includes no trace contribution from a proper Levi construction.
