# Centralizing directions in a Borel frame

`Langlands.Ngo.Local.DiscCentralDirectionsStatement` gives a sufficient
condition for the toral lift in `DiscFlagDirectionsStatement`. This is an
algebraic step motivated by the fixed flag dimension problem in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §3.7, pp. 46–47.

Fix a split pinned group over a field $k$ in good characteristic and finite
Lie coordinates $C$. Let $R\to E$ be a map of $k$-algebras with $E$ a field,
and $D\hookrightarrow E$ an injection of $k$-algebras. Suppose a Lie vector
$Y$ over $R$ becomes $\operatorname{Ad}(g)\xi$ over $E$, where $\xi$ is a
toral vector whose coordinates have invertible root discriminant. Let
$v\in R^n$ lie in the kernel of the matrix of the adjoint differential at
$Y$. Write its image in $E^n$ as
$$
v_E=r C(\operatorname{Ad}(g)y),\qquad r\in E^\times.
$$

Suppose $q$ belongs to the positive Borel over $E$ and
$\operatorname{Ad}(q)y$ differs from a Lie vector over $D$ by a vector
in the Lie algebra of the positive unipotent subgroup over $E$. Then
there is a toral vector $z$ over $D$ with
$v_E=r C(\operatorname{Ad}(g)z_E)$. Keeping $q$ explicit allows the
integrality condition to be checked after a change of frame.

In the disc setting one can take $R$ to be the power series ring, $E$
the separable closure of the Laurent series field, $D$ the integral
closure, and $r$ a power of the uniformizer. The hypotheses on the
frame and the difference must be checked separately in an application.
