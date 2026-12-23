# Rational Levi coordinates for the ambient orbit normalization

`PrincipalCuts.LeviRatioStatement` compares an analytic descent chart $D$
with rational Levi coordinates $L$ over a nonarchimedean local field of
characteristic zero. A bicontinuous `OrbitModel` $B$ identifies the ambient
groups, intertwines twisted conjugation and identifies the two unipotent
radicals. No equality of the radical Haar measures is required.

Suppose the image of $m$ under the analytic Levi chart corresponds under
$B$ to the image of $y$ under the rational chart, and `L.Toral y` holds.
Then the two half moduli agree and the analytic chart has Jacobian
`L.jac y`, the absolute determinant of $1-\operatorname{Ad}(y)^{-1}$
on the Lie algebra of the radical.

For the second conclusion take another such pair $m',cy$, where $c$ is
a rational point of the scheme center of the Levi. Let $x,x'$ be the
ambient measured orbits at the two analytic points. `B.Normalizes` requires
their discriminants to be the square roots of the moving discriminants
at rational representatives of the respective twisted conjugacy classes.
Writing $d$ for the orbit discriminant and $r$ for the analytic half
modulus, the identity for any two Jacobians $a,b$ at $m,m'$ is

$$d(x)\,r(m')\,b = d(x')\,r(m)\,a.$$

This is the last equality in `Descent.Along` when $m'$ is a central
translate of $m$. Its origin is `LeviDiscriminantStatement`, which
factors the ambient square root into the Levi square root, the half
modulus and the radical Jacobian. Central translation preserves the
Levi adjoint action. The chart comparison uses `LeviJacobianStatement`
and invariance of Haar scaling under transport. The statement applies
to both twisted and ordinary charts. It leaves the calibration of
centralizer volumes separate.
