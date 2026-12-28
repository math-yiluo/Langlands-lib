# Restricting the torus map to the centre

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.1.6–7, p. 10, each endoscopic root pulls back under $\xi$ to an orbit sum
$N\alpha$ or twice such a sum. Both expressions belong to the integral span
of roots. `RootCentre.PullsRoots` isolates this consequence as a hypothesis
on a morphism $f:T_G\to T_H$ of the tori in two split pinnings. It does
not require the finer classification of the roots by type or construct $f$.

`RootCentreStatement` gives the resulting inclusion of centres in I.1.7 (1).
For any test scheme $U$ over the field, a point $t\in T_G(U)$ central in
$G$ maps to a point central in $H$. Here centrality includes commutation
after arbitrary change of test scheme. Integral span matters because the
centre can have components outside its identity component.

When the field $k$ is algebraically closed and $G$ is locally of finite
type, each element of the abstract centre of $G(k)$ has a unique lift to
$T_G(k)$. There is a unique group homomorphism
$Z(G(k))\to Z(H(k))$ taking such an element to the image of its lift
under $f$ followed by $T_H(k)\hookrightarrow H(k)$. This formula is
`RootCentre.Restriction`. Equivariance for Galois actions is a separate
question.
