# Change of elliptic bases on Weyl invariants

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.4 p. 433 and IV.1.5 pp. 437–438, pass from a change of elliptic basis at each Levi to an identification of the invariant spaces and compose the trace transform with it. `PW.Levi.LeviBasisTransitionStatement` isolates this last step.

For each index $m$ take a complex inner product space $V_m$ of distributions, with orthogonal blocks indexed by $X_m$, uniformly bounded block dimensions at this Levi, a size on the labels and a twist dimension $d_m$. Two systems $a,b$ of algebraic orthogonal bases respect these blocks. In each basis at each Levi the norms of the vectors take finitely many values. `inCoordinates` gives the associated Paley–Wiener data, using the size of the label of each vector. The product of the resulting spaces gives the finite Levi sum in the application. The statement also allows an arbitrary product.

Suppose two actions of a group $W$ by continuous complex linear equivalences are given, one for each product. The common `Pullback` supplies an index $m'=m'(s,m)$, a linear map $P_{s,m}:V_m\to V_{m'}$ and a function $t_{s,m}:i\mathbb R^{d_m}\to i\mathbb R^{d_{m'}}$. `Pullback.Acts` requires, in the respective coordinates,
$$
 (sF)_m(v,z)=F_{m'}(P_{s,m}v,t_{s,m}(z))
$$
for every distribution and every imaginary parameter. Here a family is extended linearly in the distribution using its basis. In the Weyl action these are inverse transports, with any phase included in $P_{s,m}$. The actions satisfy the group laws by hypothesis. No independent laws on the three components of `Pullback` are needed.

The statement gives a continuous linear equivalence $e$ of products preserving evaluations on every distribution at all complex parameters. It intertwines the two actions and induces a continuous linear equivalence $u$ on the fixed subspaces. For any map $p:T\to Q$ from tests to a topologized complex vector space, prescribe values $D(f,m,v,z)$ linear in $v$ at the imaginary twists. `ReadsTrace` for $\Phi:Q\simeq_L \mathrm{PW}_a^W$ asks for $\Phi(p(f))_m(a_i,z)=D(f,m,a_i,z)$ on the basis at $m$. This holds exactly when $u\circ\Phi$ satisfies the corresponding equations in basis $b$.

The derivation uses `PW.PaleyWienerBasisStatement` at each index, uniqueness of the entire extension from imaginary parameters, and the fact that equality of two linear maps can be tested on a basis. Identification of the actual distribution bases, compatibility with Weyl transport and the initial trace homeomorphism are separate hypotheses in this comparison.
