# A common vector from separate cyclic coefficient bounds

`IsCentralizerFactor` says that a group homomorphism $j:G\to M$ has image
which, together with its centralizer, generates $M$. Consider a finite family
of such homomorphisms with pairwise commuting images and an irreducible
norm-preserving action $\rho$ of $M$ on a nonzero complex Hilbert space.
`HasFiniteCyclicCoefficients.exists_simultaneous` shows that if each
restriction has a nonzero vector with finite cyclic coefficients, then there
is one nonzero vector with this property for all the restrictions.

The argument is an internal Hilbert space consequence of the definition in
`KPLeviCyclicCoefficients`. For one restriction $\pi$, let $v$ be its given
vector. The vectors $Tv$ for bounded intertwiners $T$ form the linear
subspace `commutantOrbit`. On this subspace all the coefficient functions
belong to the same finite-dimensional space as for $v$, since the operator
$A$ in the coefficient for $Tv$ can be replaced by $T^*AT$ for $v$.
The adjoint intertwines by unitarity. The coefficient functions depend
continuously on the vector for the topology of pointwise convergence, so
the bound holds on the closure $W$ too.

Let $P$ be orthogonal projection onto $W$. The centralizer preserves $W$
and commutes with $P$. Thus the common kernel of the operators $P\pi(g)$
is closed and invariant under $M$. It omits $v$ since $Pv=v\ne 0$, hence
is zero by irreducibility. Inductively replace a nonzero vector $x$ by a
nonzero $P\pi(g)x$ for the next factor. This gives the new bound and
preserves all the previous ones by `HasFiniteCyclicCoefficients.map`.
