# The normalized spherical contribution of a fixed class

In *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1, p. 1204, Mœglin and Waldspurger give the two-sided action on the automorphic discrete part. On p. 1205 they normalize the unramified extension away from the chosen places by trivial action on the spherical vectors. `Langlands.Endoscopy.TwistedDiscrete.SphericalFixedTraceStatement` is a derived trace calculation for one such factor under a fixed-line hypothesis. It assumes the model admits a twisted equivalence. No existence of a global extension or separation of proper Levi terms is asserted.

Let $G$ be a measurable group with measurable multiplication and left invariant measure $\mu$. Let $\pi$ act on a complex Hilbert space $H$ by bounded operators preserving norms and inner products with almost everywhere strongly measurable orbits. Write $\rho$ for its restriction to a closed irreducible invariant subspace $W$. Let $E$ be a closed subspace equal to the closed span of the values of the bounded intertwiners $T$ from $W$ into $H$ with image in $E$. Assume their space $M$ is finite dimensional. Suppose $W^K=\mathbf Cw_0$ for a subgroup $K$ and a unit vector $w_0$.

Let $\theta$ be an automorphism preserving $K$ in both directions and $\omega$ a circle-valued character trivial on $K$. Let $U$ on $H$ and $A$ on $W$ be unitary, with $UE\subseteq E$ and
\[
\pi(\theta g)U=\omega(g)U\pi(g),\qquad
\rho(\theta g)A=\omega(g)A\rho(g).
\]
The statement gives a unique phase $c$ for which $cA$ fixes $W^K$ pointwise and there is an endomorphism $B$ of $M$ with the following properties. For every $T\in M$ and $w\in W$,
\[
(BT)(cAw)=U(Tw),\qquad (BT)(w_0)=U(Tw_0).
\]
In particular the multiplicity action is read off from the ambient twist by evaluation at the spherical vector.

For every integrable left $K$-invariant test $f$, let $X=\int_G f(g)\pi(g)\,d\mu(g)$ in the sense of integration on each vector. Write $X_W=P_W X\iota_W$ for its compression and $a=\langle w_0,X_Ww_0\rangle$, linear in the second variable. The image of $X_W$ lies in $\mathbf Cw_0$. Both compressions below are trace class and satisfy
\[
\operatorname{tr}(P_E XU\iota_E)=a\operatorname{tr}_M(B),\qquad
\operatorname{tr}(P_E X\iota_E)=a\dim M.
\]
If $f$ vanishes almost everywhere outside $K$ and has integral one, the statement gives $a=1$ and the two traces reduce to $\operatorname{tr}_M(B)$ and $\dim M$. This includes the normalized characteristic function when $K$ is measurable of positive finite measure.
