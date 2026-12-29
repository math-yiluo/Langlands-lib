# Multiplicity of joint fixed parameters

`Langlands.Endoscopy.MW.ProductFiberStatement` gives a counting form
of Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, I.3.3, pp. 60–61, (2). It applies the kernel formula
to the products themselves, using equivalence by the Weil-fixed Levi
center.

Work with a dual subgroup $M$ in a twisted matrix L-group and a center
chart for a standard Levi $S$ with finite acting group. The based twist
$t$ must agree with the matrix twist on the fixed center. Assume that
the Levi is a reductive matrix model and that some positive power of
the twist belongs to its dual. Fix an ambient central cocycle $a$ and
a Levi datum $D$ with parameter $\widetilde\zeta$. Let $z$ be central
in the dual Levi and suppose that $E$ is a product with parameter
$wz\widetilde\zeta$ and cocycle $a$, where $w$ is Weil-fixed and central
in the dual Levi.

`M.productFiber D z E` consists of the classes of joint Weil- and
twist-fixed central elements $v$ modulo the ambient center for which
there is a product at $vz\widetilde\zeta$ with the same cocycle $a$
equivalent to $E$ by some Weil-fixed central element of the dual Levi.
Only equivalences of this form enter the count. Each class counts
once regardless of the number of equivalences.

The fiber is nonempty and finite. Its cardinality is
$$
\left|\det\left(1-t\mid
 A_S / (A_S^t + A_G)\right)\right|,
$$
where $A_S$ is `S.realSpace`, $A_G$ is `S.globalSpace` and $t$ acts
by `t.rotate`. These are split spaces of the based datum. Moreover, a
class in this fiber belongs to `M.ellipticClasses D z` exactly when
$E$ is elliptic. This last assertion includes the possibility that
the ellipticity witness uses a different representative of the class
or a cohomologous cocycle.
