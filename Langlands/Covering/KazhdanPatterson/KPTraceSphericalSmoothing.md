# A symmetry criterion for smoothing

`HasSphericalSymmetry` is an internal sufficient condition for `KPTraceSmoothing`,
motivated by bi-unitary tests on split archimedean covers. It asks for a
homeomorphic anti-involution $\tau$ fixing the function $f$. For each $g$ there
must be a factorization $\tau(g)=agb$ where right translation by $a$ and left
translation by $b$ preserve $f$. In the bi-invariant case one can take both
factors in the subgroup giving the invariance.

`HasSphericalSymmetry.smoothing` assumes a locally compact second-countable
topological group with its Borel measurable space, a Haar measure invariant
also on the right, and integrability of $f$. Let $T$ be the integrated operator
in a strongly continuous irreducible isometric complex Hilbert representation
$\pi$. By changes of variable, $T\pi(a)=T$ and $\pi(b)T=T$, hence
$T\pi(\tau(g))T=T\pi(g)T$. Expand the middle $T$ of
$T\pi(g)T\pi(k)T$ as an integral. Replacing the integration variable $y$ by
$\tau(y)$ preserves the measure by `Whittaker.map_eq_self_of_antiInvolution`
and preserves $f$. The preceding identity reverses the product between the
outer copies of $T$, and applying it separately to $k$ and $g$ gives
$T\pi(k)T\pi(g)T$.

`range_le_span_of_symmetric_insertions` turns this symmetry into a rank bound.
The coefficient closure theorem
`Archimedean.mem_coefficientClosure_of_irreducible` extends the identity one
insertion at a time to arbitrary bounded operators. If $T$ is nonzero, fix
$v$ with $Tv\ne 0$ and set $L(z)=\langle Tv,z\rangle$. Insert the operators
$z\mapsto L(z)v$ and $z\mapsto L(z)x$ and evaluate at $v$. Cancelling
$L(Tv)\ne 0$ shows that $Tx=L(Tx)L(Tv)^{-1}Tv$. Thus the range lies in a
subspace of dimension at most one, which suffices for trace class.
