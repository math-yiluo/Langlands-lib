# Central representatives for global descent

`Langlands.Stabilization.Descent.DescentCentralLiftStatement` is the
centralization argument in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, VII.7.3(1) and the following remark, p. 875,
with the consequence used in VII.7.5, p. 881.

Use the geometric inclusions and localization maps of `DescentSelection`.
The selected set $S$ consists of the elements of $Y^\star$ meeting the
prescribed local double classes at every place. The local sets $K_v$
model $\{1\}$ on $V$ and the lifted hyperspecial sets away from $V$.
Assume an equivariant exact sequence of geometric points

$$
1\longrightarrow Z\xrightarrow{j} I\xrightarrow{p} A\longrightarrow 1
$$

with $Z$ abelian and $j(Z)$ central. In the application $I$ represents
$I^\star(\bar F)$, $Z$ its centre, and $A$ the geometric points of
$\bar G^\star_{\mathrm{AD}}$. The local maps $q_v:J_v\to B_v$ to
the corresponding local adjoint groups commute with localization
$l_v:A\to B_v$ and respect the actions. Assume that $q_v$ kills each
value of the boundary cocycle for every $k\in K_v$. The arithmetic input
is the neutral fibre case of the local-global principle for $A$ used on
p. 875. A locally constant class trivial under every restriction to
$B_v$ is trivial in $H^1(\Gamma,A)$.

For each $y\in S$ the statement gives $w=D.j(a)y$ with $a\in I$,
still in $S$ and representing the same double class. The cocycle of
$w$ is central and lifts to a locally constant $Z$-cocycle.
The conjugation map $i\mapsto w^{-1}D.j(i)w$ is equivariant on
geometric points. In particular the selected invariant classes belong
to the image of $H^1(\Gamma,Z)$, as needed for the subgroup argument
in VII.7.5. This is a statement on points with actions. It does not
construct an isomorphism of group schemes.
