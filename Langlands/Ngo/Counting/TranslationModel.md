# A finite-order automorphism over the ground field

Geometric points of a finite type scheme are periodic and thus rational over finite extensions. A model over the original base is obtained by translating with the extension parameter and acting on that parameter by inverse Frobenius.

Let $k$ be finite of cardinality $Q$ and write $K=\bar k$. For a scheme
locally of finite type over $k$, `rationalize` uses `finiteFieldPoint` to
obtain a positive period of a $K$-point under geometric Frobenius.
Iteration on points is precomposition by the corresponding power of the
spectrum automorphism. `fieldPointsEquivFrobeniusFixedPointsRefl` then
expresses the point as the extension of an $E$-point for the finite Galois
extension $E/k$ of that degree with its chosen embedding into $K$.

For a finite extension field $E$, write $P=\operatorname{Spec} E$ over
$k$. The structure map is finite and étale by finiteness and separability.
The $Q$-power Frobenius $F_P$ is the spectrum map of the finite-field
Frobenius automorphism. `transitive` shows that any two $K$-points of $P$
are related by a nonnegative iterate of $F_P$. Indeed the corresponding
embeddings agree on $k$ and are related by a power of $Q$-power Frobenius,
by `FiniteField.exists_apply_eq_pow_card_pow_of_comp_eq`.

The construction `shift` applies to any $P$ with invertible $F_P$. Given
an action of $G$ on $X$ and $q:P\to G$, define on $Y=X\times_k P$
$$
 e(x,t)=(q(t)\cdot x,F_P^{-1}(t)).
$$
These formulas are identities on test points. `skew_comp` computes the
composition of maps $(x,t)\mapsto (r(t)\cdot x,v(t))$ using naturality
and the action law. In particular the inverse of $e$ uses $v=F_P$ and
$r(t)=q(F_P(t))^{-1}$. Every nonnegative power of $e$ is of the same
form by `pow_skew`. If both $\operatorname{Hom}_k(P,G)$ and
$\operatorname{Hom}_k(P,P)$ are finite, two distinct powers agree.
Cancelling the smaller power proves `shift_periodic`. For the field
parameter these finiteness hypotheses follow from `finite_points` when
$G$ is of finite type. This realizes the finite-order model used to
reduce geometric translation to the rational count in `CompactModelCount`.
