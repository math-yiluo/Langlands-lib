# The factor at a refined class from the orbit refinement

`Langlands.Endoscopy.Weighted.Unramified.classFactor` proves
`ClassFactorStatement` from [ClassFactor](ClassFactor.md), the factor
comparison of Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§5.4 (5), for one surviving twist $y$ and one summand $L$ of the weight
decomposition. The theorem lists the universe parameters of the statement
explicitly, in the statement's order, so that its type is the statement
itself. It imports only the statement's module.

## Notation

Fix the data of the statement. Write $\omega_M$ for the matching character
`P.L.ω` of the Levi $M$, so that the hypothesis on `C.ω` says that the
character of the ambient group restricts to $\omega_M$ on $M$. Write
$\lambda_1$ and $\lambda_Z$ for the extensions `P.L.U.target.extension o'`
and `P.L.U.source.extension o` of the target and source characters with
origins $o'$ and $o$, and $\delta=$ `P.L.q j.val` for the endoscopic point
of the row. For a rational Lie class $q$ of the twist $y$ write
$z_q=f(\operatorname{embed}_{y,L}(\operatorname{pr}(X_q)))$ for its Lie point
in the space of the `LieOrbitFactor` $d$, $\gamma_q$ for the twisted point
$e_q\cdot\eta$ (`P.L.P.left (e q) η`) and $\operatorname{coef}(\gamma,z)$
for `OrbitEmbedding.coefficient` of the orbit embedding $i$ with the
conjugation $c$, the pairing $P_0$, the Weil torus $Z$, the root data
$(r,\nu)$ and the extensions $\lambda_1,\lambda_Z$ at $\delta$.

## The orbit refinement

`OrbitExpansion.refinement` is applied to the character diagram $b$, the
regularity of the abelianized complex at $1$ and the parameter of the source
character, the map $v\mapsto f(\operatorname{embed}_{y,L}(v))$ of Lie points
with its equivariance on the simply connected coordinates, the refinement
data $(\pi,\operatorname{pr},X)$ of `C.A y`, the orbit expansion $m$ and the
index $(q,a)$. Its embedding of the refined Levi is `C.intoLevi y`, the Levi
restriction of the inclusion defining the transporters, and its character is
$\omega_M$. It gives

$$
\operatorname{coef}(\gamma_q,z_q)\,
\omega_M\bigl(\operatorname{intoLevi}_y(t_{q,a})\bigr)
=\operatorname{scalar}(e_0\cdot\eta)\,
d.\operatorname{factor}\bigl(f(\operatorname{embed}_{y,L}(p_{q,a}))\bigr),
$$

where $t_{q,a}$ is `scOrbitTransporter` and $p_{q,a}$ is `scOrbitPoint` of
the refinement, and the scalar is `OrbitEmbedding.scalar` at the base point
$e_0\cdot\eta$.

## The factor of the surviving class

The twisted point $\gamma_q$ is `SurvivingClasses.source` of $(y,q)$: both
have the descent point $\varphi(y,q)$ as image in the ambient space (the
hypothesis on the included exponentials and `SurvivingClasses.incl_source`),
and the inclusion `P.L.incl` is injective (`P.L.injective`).

For this $q$ the hypothesis on matching diagrams supplies a diagram $k$ at
$(\delta,\operatorname{source}(y,q))$ and a geometric transporter $g$ with
$z_q=g\cdot x$ whose adjoint factor is the root unit times the inverse
pairing at the transported pinning `i.pinAt c g`. Then
`ClassDescent.moved_factor`, with the restriction of the character and the
neutrality hypothesis at $(y,q)$, writes `C.factor (y,q)` as the adjoint factor
times the source lift at $\operatorname{source}(y,q)$ divided by the target lift
at $\delta$. On the other side, `OrbitEmbedding.coefficient_smul`, with the
equality of the kernel character and $d.\chi$ given by
`CharacterDiagram.restriction`, evaluates
$\operatorname{coef}(\operatorname{source}(y,q),g\cdot x)$ as `mwAbsoluteAt`
at the pinning `i.pinAt c g`. Since the lifts take the value $1$ at $o$ and
$o'$, `UnramifiedLift.lift_eq` identifies them with the values of
$\lambda_Z$ and $\lambda_1$. Unfolding `mwAbsoluteAt` and `mwAbsolute`, both
sides equal

$$
\operatorname{rootUnit}\cdot\lambda_1(\delta)^{-1}\,
\lambda_Z(\operatorname{source}(y,q))\,
P_0(\text{pinning},Z)^{-1},
$$

and a ring normalization in $\mathbb C$ gives

$$
\texttt{C.factor}\,(y,q)=\operatorname{coef}(\gamma_q,z_q).
$$

## Conclusion

In the goal, the factor is replaced by this coefficient, $\kappa_y$ by the
scalar at the base point (the hypothesis on $\kappa_y$), the Lie row factor
$\Delta_L$ by $d.\operatorname{factor}\circ f$ at its point, and that point
by $\operatorname{embed}_{y,L}(p_{q,a})$ (`ClassDescent.points`). The
transporter `(C.A y).transporter q a` is the inclusion of $t_{q,a}$, which
is the image of $\operatorname{intoLevi}_y(t_{q,a})$ in the ambient group, so
the restriction hypothesis on `C.ω` turns its character value into
$\omega_M(\operatorname{intoLevi}_y(t_{q,a}))$. The goal is then the
displayed identity of the orbit refinement.

No hypothesis of the statement is strengthened, and no further assumption is
made. The theorem depends only on the axioms `propext`, `Classical.choice`
and `Quot.sound`.
