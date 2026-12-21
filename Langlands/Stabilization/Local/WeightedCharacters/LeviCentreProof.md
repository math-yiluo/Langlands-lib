# Decomposing a fixed point of the dual Levi centre

`leviCentreFixedPoints` proves
[`LeviCentreFixedPointsStatement`](LeviCentre.md), the finite group form
of the lemma in Mœglin–Waldspurger, vol. 2, X.4.1, p. 1175.
The construction adapts the logarithm argument of
[`LeviCenterProductProof`](../../../Endoscopy/Weighted/LeviCenterProductProof.md)
to independently chosen universes for the lattices, index set and acting
group. Here the subgroup sits directly in the dual torus.

Write $c_i$ for a simple coroot. Given $t\in Z(\widehat M)^A$, prescribe
$g(c_i)=\log(t(c_i))$ for every simple index, using the principal logarithm
at each value. Linear independence makes the linear combination map from
the free abelian group on the simple indices injective. The divisibility of
$\mathbb C$ gives the extension property `Module.Baer.extension_property`,
so `extend_simple` extends these prescriptions to a linear map on the
whole cocharacter lattice $Y$.

In `invariantSimpleCorootLog` average the resulting $g$ over the coweight
maps of $A$. Left multiplication permutes the summands. Each coweight map
permutes the simple coroots and $t$ is fixed, so each summand agrees with
$g$ on them. In particular the average $f$ vanishes on the coroots indexed
by $S$.

`matchSimpleInNeutral` uses the family
$$
F(z)(y) = \exp(z f(y)), \qquad z\in\mathbb C .
$$
Every $F(z)$ lies in $Z(\widehat M)^A$. Evaluation at each $y$ is continuous,
so the image is connected and contains $F(0)=1$. Hence $u=F(1)$ belongs to
the identity component. It agrees with $t$ on every simple coroot. No
continuity of the chosen logarithms is needed.

Thus $t/u$ is fixed and kills all simple coroots.
`leviCentre_simple_eq_univ` applies the integral span property of a base
to the kernel of the additive form of the character, showing that it kills
every coroot. This gives $t=(t/u)u$ in the required product. Conversely
both factors belong to the fixed Levi centre, which is closed under
multiplication. The argument only uses $S\subseteq\Delta$ for the
coroot equations. Stability of $S$ is part of the Levi interpretation.
