# First variation of the chamber weight

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.5, pp. 194–195, multiply a family of heights by a family of root
factors. In the exponent the logarithms enter additively. Arthur, *The local
behaviour of weighted orbital integrals*, §5 (5.5)–(5.7), pp. 248–249,
and §6 (6.1)–(6.2), pp. 250–251, separates a further change in heights
coming from an outer integration variable. `WeightVariationStatement`
states two Euclidean identities for studying such a change through the
regular line formula of `ChamberWeight`. This module gives no proof and
makes no identification of individual coefficients with Arthur's
auxiliary families.

Let $n$ be the dimension of `relativeSpace R a`. The faces in `rayFaces`
have relative Levi rank $n-1$, with the set empty when $n=0$. `UnitRays`
chooses a unit vector $N_Q$ in the relative space with positive set $Q$
for each such face. `ChamberBoundaryStatement` asserts existence of this
choice and of a real linear form $\Lambda$ regular for the ambient and
all these Levi systems. For this form, any such choice of unit vectors,
each chamber $P$ and each $y\in a$, it requires

$$
\frac{i\Lambda(y)}{\theta_P(\Lambda)} =
\sum_{Q\subseteq P,\ Q\in\mathrm{rayFaces}}
\frac{\langle N_Q,y\rangle}{\theta_{P\cap R_Q}(\Lambda)},
\qquad R_Q=\mathrm{leviRoots}(R,Q).
$$

To see the normalization, take $\Lambda$ vanishing on the center, by
projection to the relative space. The simple vectors lie in that space.
Each ray of the chamber omits one simple vector $v$ from the Levi basis,
as encoded by `faceIndices`. Its unit vector is orthogonal to the
remaining basis and pairs positively with $v$. The Gram covolume of
the whole basis equals that of the remaining basis times
$\langle N_Q,v\rangle$. Expansion of the relative projection of $y$ in
this basis gives the displayed formula with the normalization of `theta`.

For signed heights $H,K$, let $k_Q$ be any specified common projection
of $K_P$ to `faceSpace R a Q` on the chambers containing $Q$.
`FirstVariationStatement` asks for the real derivative of the complex
weight of $H+tK$ at every $t$. It is the negative sum over the rays of
$\langle N_Q,k_Q\rangle$ times `onFace R a (H + t • K) Q`, the Levi
weight with height at $S$ read at $Q\cup S$. Indeed the regular line
formula has terms $(-i\Lambda(H_P+tK_P))^n/(n!\,\theta_P(\Lambda))$.
For $n>0$ differentiation supplies the minus sign and the factor
$i\Lambda(K_P)$, leaving the factorial $(n-1)!$. The boundary formula
and regrouping chambers above each ray give the Levi line formula.
The pairing depends only on $k_Q$ because $N_Q$ belongs to the face
space. At rank zero the weight is constant. This derivation uses the
family condition along the line and allows the final heights to be signed.
