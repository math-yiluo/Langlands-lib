# Naturality of the reordering operator

`MainDiagram.ReorderNaturalityStatement` concerns the first square of
Step 5 in AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, Theorem 6.5.1 (pp. 117–118). The operator convention is
that of §1.7, as in `GenericIntertwining.WeylProduct`.

Fix parabolics $A,B$ with the source Levi closed, a lift $w$ carrying their
Levi subgroups to each other, and a measure on the Weyl quotient. Use two
families of representations $\tau_z,\pi_z$ of the Levi of $A$ on a common
vector space. A `Reordering` includes an equivalence
$\Phi_z:\tau_z\to\pi_z$ for every parameter. Pullback by conjugation by
$w^{-1}$ gives the target equivalence `atTarget` on the same vectors.

Write $R'_z:I_A(\tau_z)\to I_B(w\tau_z)$ and
$R_z:I_A(\pi_z)\to I_B(w\pi_z)$ for `right` and `left`. On a punctured
neighborhood of some $z_0$, assume smoothness of $\pi_z$ and integral
formulas for both operators. Each is the same scalar $a(z)$ times its
own convergent Weyl integral. For every input at zero, assume there is a
family of input sections extending it such that all point evaluations of
both composites against algebraic dual tests are meromorphic in $z$ and
continuous at zero. The conclusion is

$$
 I_B(w\Phi_0) R'_0 = R_0 I_A(\Phi_0).
$$

In the intended use $w$ is the reordering lift of $w_2$, and $\Phi_0$ is
the normalized identification on the sorted row. The two deformations
must match under $\Phi_z$. This does not require the varying inducing data
on the original line in Step 2 to be fixed by the reflection away from zero.
The statement leaves the choice and normalization of $\Phi_0$ to the
application.
