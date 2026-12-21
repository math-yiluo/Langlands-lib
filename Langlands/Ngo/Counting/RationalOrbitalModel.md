# The orbital model of a rational twist

`RationalOrbitalModelStatement` assembles the stabilizer, finite representatives and measure data in the computation of one class in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 8.2.5, pp. 145–146. It is an intermediate implication using the conventions of `RationalKernelOrbits`, `RationalOrbitDescent` and `OrbitalMass`.

Think of $f:A\to T$ and $i:H\to G$ as extension of torus and ambient points. They are topological embeddings and $t:T\to G$ is a closed embedding. The torus groups are commutative. Frobenius acts by $\sigma,\rho$ with $\rho t=t\sigma$, fixes $i(H)$ pointwise, and every $\sigma$-fixed element belongs to $f(A)$. Let $t(z)\rho(b)=b$ and suppose $d:A\to H$ satisfies $t(f(a))b=b i(d(a))$. For the point $y$ in an $H$-set $Y$, assume
$$
 h\in J=\operatorname{Stab}_H(y)\quad\Longleftrightarrow\quad b i(h)b^{-1}\in t(T).
$$
In the model application this uses the geometric stabilizer identification in addition to the formula for the descended stabilizer. Then $d(A)=J$, the subgroup $J$ is closed, and $d$ induces a topological group isomorphism $E:A\to J$.

For the second conclusion take a commutative group $P$ acting on $X$, with compatible Frobenius permutations $s,\delta$, a finite skeleton of the twisted groupoid and a twist $p\in P$. Let $\pi:A\to P$ have compact open kernel $M$ and image $P^s$. Suppose $K\subset H$ is a subgroup preserving $U\subset Y$. The translated locus for the test $R$ at $b$ must equal the locus of cosets $hK$ with $h^{-1}y\in U$. Give a bijection $q$ from the fixed twist to that translated locus taking the arrow relation for $\pi(a)$ to and from the relation for $d(a)$.

For Borel structures as in the statement, a measure $dg$ on $H$, a right invariant Haar measure $dt$ on $A$, and a quotient measure $\nu$ compatible with $dg$ and $E_*dt$ on the left quotient by $J$, the conclusion is `IsOrbitalModel` with volume $dt(M)$. This includes a finite unit transversal. The construction transports the arrow homomorphism by $E^{-1}$. Its kernel is $E(M)$, so the volume is computed in the original torus. The normalization $dg(K)=1$ enters separately when `FixedMass` evaluates an orbital integral.
