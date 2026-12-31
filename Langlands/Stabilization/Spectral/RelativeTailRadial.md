# Hilbert radial equation for the relative truncation tail

`Langlands.Stabilization.Spectral.RelativeTailRadialStatement` connects `TruncatedRadial` with `IsRelativeTailSection` from `RelativeTailHilbert` and the inducing space of `InducingRadial`.

Use the induction, torus, cocharacter, reflection, restriction and compactness data of `TruncatedRadialStatement`. Let $Q$ be the index of any subset of the simple roots, $\Lambda$ its relative truncation at any parameter, and $X,(v_j)$ a frame and basis satisfying `CorootHeightEquation`. Let $f$ represent a level eigenrow with eigenvalue $s$. Write $u_b$ for the height section of its $Q$ constant term at coroot coordinate $b$ and $z(m,k)=j_Q(m)k$ for the product of the Levi image and a compact point.

Assume $W$ is a relative tail section for these data. Its values lie in $H=L^2(M_Q(\mathbb A)^1\times K,\mathrm{leviCompactMeasure})$. The assertion gives automorphy witnesses for $u_b$ with the following properties.

* For every $b$, $W(b)$ is represented by $y\mapsto(\Lambda u_b)(z(y))$.
* On any real line $p(t)=b+tw$, the curve $W\circ p$ is twice continuously differentiable in $H$. At each $t$, the first and second derivatives are represented by the same derivatives of $t\mapsto(\Lambda u_{p(t)})(z(y))$ with $y$ fixed.
* The Hilbert vector

$$
s\,W(b)+\sum_j\left.\frac{d^2}{dt^2}W(b+tv_j)\right|_{t=0}
$$

is represented by $y\mapsto(\Lambda(L_X u_b))(z(y))$ where $L_X$ is the slice elliptic action for the norm-one projected frame. Each assertion about representatives is an almost-everywhere equality at the given parameters.

If all constant terms of $f$ at indices strictly below $Q$ vanish, take any $b$, any discrete inducing vector $a$ with section $u_b$, and any continuous complex linear boundary restriction $L$ satisfying `IsBoundaryRestriction` for that inducing space. Then $W(b)=La$.

The argument is internal. Finite interpolation of the sections on each line is preserved by relative truncation, so the derivatives can be calculated in $H$ from finitely many representatives. In the last assertion the lower constant terms vanish also for the normalized section. The truncation therefore fixes it, giving the ordinary boundary restriction.
