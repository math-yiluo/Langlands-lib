# Centralizer descent with a change of twisted heights

`FaceDescentStatement` states a pointwise formula for the weight that
arises when the outer variable of Arthur, *The local behaviour of weighted
orbital integrals*, §6 (6.1)–(6.2), pp. 250–251, changes the exponential
height part of the family in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, II.1.5, pp. 194–195. It combines the
separation in `FaceExpansion` with the Euclidean descent in
`CentralizerDescent`, extended to signed parameters. This file gives no
proof. Its inputs concern heights and restricted roots, and its conclusion
is before any integration.

Use the twisted roots and Levi space $R',b$ and the centralizer roots and
Levi space $R,a$ with $b\subseteq a$. For each twisted face $Q$, a
`FaceSections` datum gives a point $x_Q\in b$ representing $Q$. Put
$B=\operatorname{posSet}(R,x_Q)$ and $z_Q=\operatorname{centralSpace}(R'_Q)$,
where a subscript denotes Levi roots. The datum requires
$z_Q\subseteq\operatorname{centralSpace}(R_B)$ and chooses a transverse
offset for descent in $R_B$. Its `support` at $Q$ consists of the Levi
spaces $L$ for $R_B,a$ with nonzero $d(b,z_Q,a,L)$, using `dDescent`.
Its `selected` face $T(Q,L)$ is the union of $B$ with the face in $R_B$
selected by `descentSection` at this offset.

`FaceSectionsStatement` gives existence if each nonzero restriction of a
root of $R$ to $b$ is proportional to a restricted root of $R'$. Indeed
$z_Q\subseteq b$, and any such root vanishing at $x_Q$ restricts to a
multiple of a root of $R'_Q$. Thus the required center inclusion holds,
and transverse offsets exist by `WeightProjectionStatement`. For every
such datum the statement also requires $T(Q,L)$ to be a face with space
$L$ on the support. This follows by `faceSpace_descentSection` and a
small perturbation of $x_Q$ into the chosen Levi face.

For `DescendModificationStatement`, let $H'$ be the projection of $H$ in
the sense of `HeightsUnder`, and let $K$ be a second twisted height.
All three negatives are positive orthogonal sets. Let $k_Q$ be the
common projection of $K-H'$ onto the face space of $Q$. Use any functions
$f_Q$ satisfying `SeparateHeights`. The two indexed lists of roots
$\beta,\alpha$ and scales $c$ satisfy `ProjectsRoots`. For any real
parameters $t_i$, the weight of `modified b K β (c * t)` equals

$$
 \sum_Q f_Q(k_Q)\sum_{L\in\mathrm{support}(Q)} d(b,z_Q,a,L)
    \,\mathrm{retainedWeight}(R,a,H,\alpha,t,T(Q,L)).
$$

The last factor is the weight in $R_{T(Q,L)}$ of the restriction of $H$
modified by the indices with roots in that Levi. To derive the formula,
start with the modified $H'$ and add $K-H'$ at line parameter one. Apply
`SeparateHeights`, then restrict the projected signed systems of
`ModifiedProjection` to the two faces represented by $x_Q$. Apply
`SignedDescentStatement` for these Levi systems. The selected Levi roots
are exactly $R_{T(Q,L)}$. Removing the common translation from roots
outside this system gives the indicated factor. In particular, the
change of twisted heights enters only through $f_Q(k_Q)$.
